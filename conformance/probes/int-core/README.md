# Integer-core semantic probes

Units the integer reader accepts but no generic machine law covers, mainly the
unsigned operations. `tools/check_int_semantics.lean` compares the source value
and range consumption of every declaration with the checked Sierra evaluation of
the compiled unit. This tests the specification. It is not a source proof.
