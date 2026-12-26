"""Review the Core v1 owner handover independently of the trading workload."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from host_ekubo import reference, require  # noqa: E402

# The pinned Core class stores one ContractAddress and emits OwnershipTransferred.
OWNER = 907111799109225873672206001743429201758838553092777504370151546632448000192
KEYS = [51996360812347833230133819663858225085511167671444315167555682732328669086,
        553132481214675521502977957974509639062080100631756862105218886163371506175]


def challenge():
    def call(name, caller, data, expect=None, status="success"):
        return dict(name=name, address=12355, caller=caller, calldata=data,
                    expect=[] if expect is None else expect, status=status)

    def refused(caller, target):
        return call("transfer_ownership", caller, [target], [int.from_bytes(b"OWNER_ONLY", "big")], "panic")

    calls = [
        call("constructor", 11, [42]),
        refused(11, 22),
        call("get_owner", 11, [], [42]),
        call("transfer_ownership", 42, [22]),
        call("get_owner", 11, [], [22]),
        refused(42, 11),
        call("get_owner", 11, [], [22]),
        call("transfer_ownership", 22, [0]),
        call("get_owner", 11, [], [0]),
    ]
    expected = reference(calls)
    changes = {0: [0, 42], 3: [42, 22], 7: [22, 0]}
    for i, row in enumerate(expected):
        events = [[KEYS, changes[i]]] if i in changes else []
        require(row["events"] == events, f"wrong owner event at call {i}")
    for invalid in ([], [22, 33], [2**251]):
        try:
            reference(calls[:3] + [dict(calls[3], calldata=invalid)])
        except ValueError as error:
            require(str(error) == "expected one new owner address", "wrong owner ABI rejection")
        else:
            raise ValueError("accepted invalid new owner")
    return calls, expected


def check_slots(rows):
    """Also check each read and write in the live comparison, including failed calls."""
    owners = [0, 42, 42, 42, 22, 22, 22, 22, 0, 0]
    for row, old, new in zip(rows, owners[:-1], owners[1:], strict=True):
        expected = [(0, OWNER, old)]
        if old != new:
            expected.append((1, OWNER, new))
        observed = [(op[0], op[3], op[4]) for op in row["effects"] if op[0] in (0, 1)]
        require(observed == expected, f"wrong ownership storage at {row['name']}")


if __name__ == "__main__":
    try:
        challenge()
    except ValueError as error:
        sys.exit(f"[OBL-HOST-V1] {error}")
    print("Ekubo ownership reference accepted the handover and rejected stale and unrelated callers.")
