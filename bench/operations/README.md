# A new operation on recorded contract calls

**`u256_checked_mul` is not part of Cairo.** The official compiler and Starknet refuse programs that
use it. These numbers show what such an operation would save.

The core library multiplies two `u256` values with three checked 128-bit products and several
additions, about 77 steps and 28 range checks per call. If the product fits, at least one operand is below
`2^128`, so two products suffice. The [operation](../../conformance/operations/u256_checked_mul.sierra-ops)
does this for 28 steps and 8 range checks, and leaves by a second branch on overflow. Its
[Lean proof](../../conformance/operations/proofs/u256_checked_mul.lean) covers every input and every
dishonest prover. [The guide](../../docs/operation-workbench.md) explains what that proof assumes.

## Method

[`checked_mul.py`](checked_mul.py) adds a function with the operation to each compiled class. It redirects
a call of `u256_overflowing_mul` only if the code after it drops the product when the overflow flag is
set. The other calls use the wrapped product and stay as they are. So no result can change.

Both versions of a class ran the [377 recorded calls](../contracts/REPRICE.md) from the same state.
Status, return data and every system call with its data, order and own charge were equal.

## Results

Measured on the pinned Cairo 2.22.0 classes, against the official compiler's code. Six of the twelve
classes have the function.

| Class | Calls | Redirected sites | Steps | Range checks | Gas | Gas saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Clober Controller | 29 | 40 of 40 | 145,037 to 101,327 | 33,381 to 19,679 | 29,791,536 to 20,722,476 | 30.44% |
| Vesu SingletonV2 | 14 | 12 of 14 | 5,982 to 5,118 | 1,379 to 1,111 | 998,410 to 895,450 | 10.31% |
| Vesu Pool | 15 | 24 of 25 | 6,077 to 5,213 | 1,380 to 1,112 | 1,083,080 to 980,120 | 9.51% |
| Clober BookManager | 67 | 28 of 29 | 176,163 to 155,197 | 31,797 to 25,213 | 43,868,010 to 40,218,810 | 8.32% |
| Golden Token | 11 | 1 of 1 | 3,048 to 2,698 | 394 to 284 | 1,137,103 to 1,094,203 | 3.77% |
| Ekubo Core | 180 | 22 of 48 | 253,509 to 238,109 | 40,998 to 36,158 | 91,243,238 to 89,355,638 | 2.07% |
| All 377 calls | 377 | 127 of 157 | 623,903 to 541,749 | 113,044 to 87,272 | 177,672,024 to 162,817,344 | 8.36% |

No call became dearer. The six classes grew by 127 words each. The last row includes the six classes
without the function, which do not change.

### After the optimizer

`hc optimize --contract` already makes many of these products cheaper, without a new operation. On the
output of its rules `narrow` and `refund`, the operation saves less: gas of the 377 calls falls from
127,473,527 to 123,363,707, another 3.22%, and steps fall from 568,940 to 535,374. The gain is in the Clober Controller
(17,432,646 to 14,669,886), Clober BookManager (40,527,030 to 39,351,570) and the two Vesu classes. Ekubo Core
and Golden Token have no redirected call left. These optimized classes come from an exploratory run
(`--explore`), without receipts for their lowering.

The data is in [checked-mul.json](checked-mul.json) and
[checked-mul-optimized.json](checked-mul-optimized.json).

## Repeat it

```sh
make rs runners
python3 -I bench/operations/checked_mul.py --ekubo DIR --decoded DIR --ecosystem DIR --out FILE
```

The input directories are those of [`bench/contracts`](../contracts/README.md). For the second
measurement, run `bench/contracts/reprice.py --explore --rules narrow,refund --save SAVED` for both suites
first and add `--optimized SAVED`.
