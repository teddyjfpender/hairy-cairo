"""Bind the OZ ERC20 working set to the class, both VM runs and cell semantics."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'bench/contracts'))
import check_class_binding as binding  # noqa: E402
from workloads import erc20, text  # noqa: E402

FIXTURE = ROOT / 'conformance/host/erc20-cells.json'
MASK = 2**128 - 1
GAS = 2**40
TOKEN = 12345


def number(x):
    if type(x) is int and x >= 0:
        return x
    if type(x) is str and x.isascii() and x.isdigit() and str(int(x)) == x:
        return int(x)
    raise ValueError('expected canonical integer')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def scenario():
    calls = erc20()

    def send(name, data, caller=11, address=TOKEN):
        calls.append(dict(name=name, calldata=data, caller=caller, address=address, probe_status=True))

    send('transfer', [22, 0, 1])
    send('transfer_from', [11, 22, 51, 0], 33)
    send('approve', [33, 900, 0])
    send('transfer_from', [11, 22, 900, 0], 33)
    send('allowance', [11, 33])
    send('transfer', [0, 0, 0])
    send('approve', [0, 2, 0])
    send('transfer', [11, 835, 0])
    send('transfer', [11, 836, 0])
    send('approve', [33, str(MASK), str(MASK)])
    send('transferFrom', [11, 22, 1, 0], 33)
    send('allowance', [11, 33])
    send('transfer_from', [11, 11, 834, 0], 33)
    send('transfer', [22, 0, 0])
    send('transfer', [11, 1, 0], 22)
    send('balanceOf', [11])
    send('totalSupply', [])
    for name in ('name', 'symbol', 'decimals'):
        send(name, [])
    send('upgrade', [123], 22)
    send('transferOwnership', [22])
    send('owner', [])
    send('renounce_ownership', [], 22)
    send('owner', [])
    send('transfer_ownership', [11], 22)
    send('renounceOwnership', [], 22)
    # The second contract has a nonzero high limb. Exercise carry, borrow
    # and another owner's storage under identical map keys.
    def second(name, args, caller=11):
        send(name, args, caller, TOKEN + 1)
    second('constructor', text('Token') + text('TKN') + [0, 2, 11, 11])
    second('transfer', [22, str(MASK), 0])
    second('transfer', [22, 1, 0])
    second('approve', [33, 0, 1])
    second('transfer_from', [11, 22, 1, 0], 33)
    second('allowance', [11, 33])
    second('balance_of', [22])
    second('total_supply', [])
    send('balance_of', [22])
    return dict(calls=calls, include_effects=True)


def effect(e):
    tag = e[0]
    if tag in ('StorageRead', 'StorageWrite'):
        require(len(e) == 7 and e[2] == '0', 'storage domain or shape')
        read = tag == 'StorageRead'
        left, failure = e[4:6] if read else e[5:7]
        price = 5000
        result = [0 if read else 1, number(e[3]), number(e[6] if read else e[4])]
    elif tag == 'EmitEvent':
        _, _, keys, data, left, failure = e
        require(len(keys) == 3 and len(data) in (0, 2), 'event shape')
        price = 1000
        result = [2, *map(number, keys), *map(number, data)]
    elif tag == 'GetExecutionInfo':
        _, _, left, failure = e
        price = 1000
        result = [3]
    else:
        raise ValueError('unknown host request')
    require(failure == '0' and number(e[1]) - number(left) == price, 'syscall status or price')
    return result


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'))


def fingerprint(obj):
    return sha256(canonical(obj).encode()).hexdigest()


def normalize(layout, entries, result):
    k = {name: number(x) for name, x in layout.items()}
    aliases = dict(owner='Ownable_owner', pending='Ownable_pending_owner', supply='ERC20_total_supply',
                   transfer='Transfer', approval='Approval', ownerEvent='OwnershipTransferred',
                   name='ERC20_name', nameData='ERC20_name_data', symbol='ERC20_symbol', symbolData='ERC20_symbol_data')
    slots = [k['balance_11'], k['balance_22'], k['allowance']]
    cells = [k[n] for n in aliases.values() if n.startswith(('ERC20_', 'Ownable_'))]
    cells.extend([*slots, *(x + 1 for x in slots), k['ERC20_total_supply'] + 1])
    require(len(set(cells)) == len(cells) and max(cells) < 2**251, 'overlapping or oversized slots')
    calls = []
    for c, r in zip(scenario()['calls'], result['calls'], strict=True):
        require(c['name'] == r['name'] and entries[r['name']] == r['statement'], 'entry point')
        require(r['status'] in ('success', 'panic') and number(r['gas_consumed']) +
                number(r['gas_counter']) == GAS, 'status or gas')
        require(Counter(e[0] for e in r['effects']) == r['syscalls'], 'incomplete effects')
        calls.append(dict(t=c['address'], caller=c['caller'], name=c['name'], args=list(map(number, c['calldata'])),
                          ok=r['status'] == 'success', output=list(map(number, r['values'])),
                          effects=list(map(effect, r['effects']))))
    require(len(entries) == 19 and set(entries) == {r['name'] for r in calls}, 'missing entry')
    return dict(keys={n: k[x] for n, x in aliases.items()}, slots=slots, calls=calls)


def live(args, pins, work):
    # Reviewer inputs are frozen in the repository. The class file and
    # lowering bundle are untrusted until both independent checks return.
    folder, bundle = args.artifacts, args.bundle
    src = folder / 'input.contract_class.json'
    compiled = folder / 'input.compiled_contract_class.json'
    sierra = folder / 'decoded/input.sierra.json'
    entries = folder / 'decoded/input.entries.json'
    stock = folder / 'decoded/input.stock.json'
    costs = work / 'gas.json'
    require(binding.sha256_file(src) == pins['source'] and binding.sha256_file(compiled) == pins['compiled'],
            'wrong class bytes')
    ref = binding.reference(args, src.read_bytes(), work)
    subprocess.run([args.oracle, 'gas-costs', sierra, '--entry-costs', entries, '-o', costs], check=True)
    evidence = {role: (bundle / f'base.{name}.json').read_bytes()
                for role, name in [('certificate', 'cert'), ('meta', 'meta'), ('casm', 'casm'), ('sierra', 'sierra')]}
    evidence.update(entries=entries.read_bytes(), costs=costs.read_bytes())
    row = binding.bind(args, ref, src.read_bytes(), compiled.read_bytes(), evidence)
    require(row['receipt'] == pins['base'] and sierra.read_bytes() == evidence['sierra'], 'wrong base lowering')
    require({r['name']: r['statement'] for r in row['entry_points']} == pins['entries'], 'entry positions')
    import erc20_image
    erc20_image.check_binding(erc20_image.images()[0], row["entry_points"], compiled, bundle, pins)
    verify = [args.hc, 'verify', '--json', bundle, '--against', sierra, '--sierra', '--preserve-gas',
              '--costs', costs, '--entry-costs', entries, '--compact-products']
    report = json.loads(subprocess.check_output(verify, env=dict(os.environ, HC_CHECK=str(args.checker.resolve()))))
    require(report['gas'] is True and report['structured'] is True and report['lowering'] == {'base': 'complete'}
            and report['rewrites'] == ['superopt'] and binding.sha256_file(bundle / 'manifest.json') == pins['manifest']
            and binding.sha256_file(bundle / 'output.casm.json') == pins['output'], 'wrong optimized image')
    require(json.loads(subprocess.check_output([args.runner, 'token-layout'])) == pins['layout'], 'layout drift')
    fixture = work / 'scenario.json'
    fixture.write_text(canonical(scenario()))
    return json.loads(subprocess.check_output([args.runner, 'contract', sierra, '--class', src, '--stock', stock,
                                              '--entry-costs', entries, '--scenario', fixture,
                                              '--casm', bundle / 'output.ir.json']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--bundle', type=Path)
    parser.add_argument('--oz-source', type=Path, help='pristine pinned OpenZeppelin snapshot for getter binding')
    parser.add_argument('--runner', type=Path, default=ROOT / 'build/runners/release/o2-run')
    parser.add_argument('--checker', type=Path, default=ROOT / 'checker/.lake/build/bin/hc-check')
    parser.add_argument('--hc', type=Path, default=ROOT / 'rs/target/release/hc')
    parser.add_argument('--oracle', type=Path, default=ROOT / 'rs/target/release/hc-oracle')
    args = parser.parse_args()
    if bool(args.artifacts) != bool(args.bundle):
        parser.error('provide both --artifacts and --bundle for live replay')
    args.target_cairo = '2.22.0'
    sources = []
    if args.oz_source:
        sys.path.insert(0, str(ROOT / 'bench/ecosystem'))
        import prepare
        repo = 'OpenZeppelin/cairo-contracts'
        pins = binding.decode((ROOT / 'bench/ecosystem/sources.json').read_bytes())
        prepare.validate(args.oz_source, pins['repositories'][repo])
        sources = [args.oz_source.resolve() / 'packages' / rel for rel in
                   ('presets/src/erc20.cairo', 'token/src/erc20/erc20.cairo')]
    pin = binding.decode(FIXTURE.read_bytes())
    prior = binding.decode((ROOT / 'bench/contracts/results.json').read_bytes())['contracts']['openzeppelin']
    require(pin['base'] == prior['base_receipt'] and pin['manifest'] == prior['manifest_sha256']
            and pin['output'] == prior['output_sha256'] and pin['scenario'] == fingerprint(scenario()),
            'wrong ERC20 pin')
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        result = live(args, pin, work) if args.artifacts else pin['vm']
        checked = normalize(pin['layout'], pin['entries'], result)
        require(canonical(result) == canonical(pin['vm']), 'recording mismatch')
        path = work / 'calls.json'
        path.write_text(canonical(checked))
        subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '--run',
                        '../tools/check_token_storage.lean', path], check=True, cwd=ROOT / 'checker')
        import erc20_image
        machine = work / 'machine.json'
        machine.write_text(canonical(erc20_image.build_batch(checked, result)))
        subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '--run',
                        '../tools/check_token_machine.lean', machine, *sources], check=True, cwd=ROOT / 'checker')
        print('Live paired VMs' if args.artifacts else 'Recorded paired VMs',
              len(checked['calls']), 'calls,', sum(len(c['effects']) for c in checked['calls']), 'effects,',
              sum(not c['ok'] for c in checked['calls']), 'panics')


if __name__ == '__main__':
    main()
