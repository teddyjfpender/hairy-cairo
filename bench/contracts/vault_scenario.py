"""Build or inspect a two-class local fixture for the OpenZeppelin 4.0.1 mocks."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

VAULT, ASSET = 12345, 777


def binding(address, source, stock):
    return dict(address=address, class_sha256=sha256(source.read_bytes()).hexdigest(),
                stock_sha256=sha256(stock.read_bytes()).hexdigest())


def call(address, method, data, result, *errors):
    if errors:
        result = [str(int.from_bytes(e.encode(), "big")) for e in errors]
    return dict(address=address, caller=11, name=method, calldata=data,
                expect=result, status="panic" if errors else "success")


def scenario(args):
    root = binding(VAULT, args.vault, args.vault_stock)
    asset = binding(ASSET, args.asset, args.asset_stock)
    asset.update({"class": str(args.asset.resolve()), "stock": str(args.asset_stock.resolve())})
    registry = dict(format="o2-registry/v1", root=root, contracts=[asset])
    calls = [
        call(ASSET, "constructor", [0, 84, 1, 0, 83, 1, 1000, 0, 11, 11], []),
        call(VAULT, "constructor", [0, 86, 1, 0, 83, 1, ASSET, 1000, 0, 11], []),
        call(VAULT, "total_assets", [], [0, 0]),
        call(ASSET, "transfer", [VAULT, 250, 0], [1]),
        call(VAULT, "total_assets", [], [250, 0]),
    ]
    if not args.compact:
        calls.extend([
            call(ASSET, "approve", [VAULT, 100, 0], [1]),
            call(VAULT, "preview_deposit", [100, 0], [398, 0]),
            call(VAULT, "deposit", [100, 0, 11], [398, 0]),
            call(VAULT, "total_assets", [], [350, 0]),
            call(ASSET, "balance_of", [VAULT], [350, 0]),
            call(ASSET, "balance_of", [11], [650, 0]),
            call(VAULT, "total_supply", [], [1398, 0]),
            call(VAULT, "balance_of", [11], [1398, 0]),
            call(ASSET, "allowance", [11, VAULT], [0, 0]),
            call(VAULT, "deposit", [1, 0, 11], [], "ERC20: insufficient allowance", "ENTRYPOINT_FAILED"),
            call(VAULT, "total_assets", [], [350, 0]),
            call(ASSET, "approve", [VAULT, 2000, 0], [1]),
            call(VAULT, "deposit", [800, 0, 11], [], "ERC20: insufficient balance", "ENTRYPOINT_FAILED"),
            call(ASSET, "allowance", [11, VAULT], [2000, 0]),
            call(VAULT, "total_assets", [], [350, 0]),
            call(VAULT, "deposit", [2, 0, 0], [], "ERC20: mint to 0"),
            call(ASSET, "allowance", [11, VAULT], [2000, 0]),
            call(VAULT, "total_assets", [], [350, 0]),
            call(VAULT, "withdraw", [100, 0, 11, 11], [399, 0]),
            call(VAULT, "total_assets", [], [250, 0]),
            call(ASSET, "balance_of", [VAULT], [250, 0]),
            call(VAULT, "total_supply", [], [999, 0]),
        ])
    return dict(registry=registry, calls=calls, include_effects=True)


def require(condition, message):
    if not condition:
        raise ValueError(f"[VAULT] {message}")


def check(fixture, report):
    def pin(row):
        return dict(address=str(row["address"]), class_sha256=row["class_sha256"],
                    stock_sha256=row["stock_sha256"])

    r = fixture["registry"]
    require(report["registry"] == dict(format=r["format"], root=pin(r["root"]),
                                       contracts=[pin(r["contracts"][0])]), "registry changed")
    for i, (call, row) in enumerate(zip(fixture["calls"], report["calls"], strict=True)):
        label = f"calls[{i}]"
        require(row["name"] == call["name"] and row["status"] == call["status"]
                and row["committed"] == (call["status"] == "success")
                and row["values"] == list(map(str, call["expect"])), f"{label} outcome")
        require(row["execution_context"]["contract_address"] == str(call["address"])
                and row["execution_context"]["caller_address"] == "11", f"{label} dispatch")
        children = [e for e in row["effects"] if e[0] == "CallContract"]
        for _, _, address, selector, data, _, tag, values, child in children:
            context = child["execution_context"]
            require(address == context["contract_address"] == str(ASSET)
                    and context["caller_address"] == str(VAULT) and context["entry_point_selector"] == selector,
                    f"{label} nested dispatch")
            require(child["status"] == {"0": "success", "1": "panic"}[tag], f"{label} nested status")
        if call["name"] == "total_assets":
            require(len(children) == 1 and children[0][4] == [str(VAULT)] and children[0][6] == "0"
                    and children[0][7] == row["values"] == children[0][8]["values"], f"{label} asset balance")
        if i in (17, 20):
            # An allowance write may precede a token panic. A successful
            # nested transfer can also be reversed by the vault afterwards.
            child = children[-1][8]
            require(child["status"] == ("panic" if i == 17 else "success")
                    and child["syscalls"]["StorageWrite"] > 0 and child["syscalls"]["EmitEvent"] > 0,
                    f"{label} missing tentative token effects")
    print(f"checked {len(fixture['calls'])} vault and token calls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["vault", "vault_stock", "asset", "asset_stock"]:
        parser.add_argument(arg, type=Path)
    parser.add_argument("--compact", action="store_true", help="stop after the first balance change")
    parser.add_argument("--check", type=Path, help="inspect a runner report instead of emitting a scenario")
    args = parser.parse_args()
    fixture = scenario(args)
    if args.check:
        check(fixture, json.loads(args.check.read_bytes()))
    else:
        print(json.dumps(fixture, indent=2))


if __name__ == "__main__":
    main()
