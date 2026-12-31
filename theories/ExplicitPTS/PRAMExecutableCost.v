From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetDispatchCompiled NetChosenLayout NetVerificationFunds
 PRAMState PRAMSourceTape PRAMCodeCost PRAMCompileAndTag.
Definition coefficient:=NetDispatchCompiled.cost+1+30*(2+NetDispatchCompiled.cost*PRAMCodeCost.growth).
Local Opaque NetDispatchCompiled.cost PRAMCodeCost.growth.
Lemma price p e cs t:agents(commands cs)<=t->charge p e cs<=coefficient*(e+p+8+((p+3)^2+20)*t).
Proof. intro Size;set(q:=(p+3)^2+20);set(N:=e+p+8+q*t);fold q N.
 assert(B:1<=N)by(unfold N;lia).
 assert(H:q*agents(commands cs)<=q*t)by(apply Nat.mul_le_mono_l,Size).
 assert(C:allowance p e cs<=NetDispatchCompiled.cost*N).
 { unfold allowance,N;fold q;apply Nat.mul_le_mono_l;lia. }
 assert(Q:1<=q)by(unfold q;lia).
 assert(U:agents(commands cs)<=q*t)by(eapply Nat.le_trans;[exact Size|nia]).
 assert(P:p+e+agents(commands cs)+10<=2*N)by(unfold N;lia).
 assert(G:allowance p e cs*PRAMCodeCost.growth<=(NetDispatchCompiled.cost*N)*PRAMCodeCost.growth)by(now apply Nat.mul_le_mono_r).
 unfold charge,coefficient;nia.
Qed.
Theorem assembly a mode f z cs:agents(commands cs)<=f(grade_size z)->
 charge(ports a z)(extra a mode z)cs<=coefficient*(compile_charge a mode f z+2).
Proof. intro L;eapply Nat.le_trans;[exact(price _ _ cs _ L)|apply Nat.mul_le_mono_l;unfold compile_charge;lia]. Qed.
