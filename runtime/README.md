# Checking the internal-consistency proof

```sh
cd runtime/
cargo run --release --locked -- check ../explicit/examples/consistency.xpr
```

The checker prints `accept` and exits with code 0 on success.
