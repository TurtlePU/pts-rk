From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetControl NetCircuit NetPortSymbols NetCircuitSymbols
 RAMPortScalar RAMPortGenerator NetDispatchCompiled NetDispatchSites PRAMPortDispatch PRAMCodeTag
 PRAMCompileAlphabet PRAMMergeCompiler PRAMVerifierBase NetPortVerifier.

Definition native_dec (x y:NetPortSymbols.symbol):{x=y}+{x<>y}.
Proof. repeat first [apply Bool.bool_dec|apply Nat.eq_dec|decide equality]. Defined.
Definition circuit_dec (x y:NetCircuitSymbols.symbol):{x=y}+{x<>y}.
Proof. repeat first [apply native_dec|apply Bool.bool_dec|decide equality]. Defined.
Definition gen_dec (x y:RAMPortGenerator.symbol):{x=y}+{x<>y}.
Proof. repeat first [apply circuit_dec|apply edec|apply Bool.bool_dec|decide equality]. Defined.
Definition compiler_dec (x y:PRAMCompileAlphabet.symbol):{x=y}+{x<>y}.
Proof. repeat first [apply name_dec|apply Nat.eq_dec|apply Bool.bool_dec|decide equality]. Defined.
Definition symbol_dec (x y:NetPortVerifier.symbol):{x=y}+{x<>y}.
Proof. repeat first [apply gen_dec|apply compiler_dec|decide equality]. Defined.
