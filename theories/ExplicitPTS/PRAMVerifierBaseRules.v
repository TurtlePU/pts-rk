From Stdlib Require Import List.
From PTSrk.ExplicitPTS Require Import RAMGeneratorBridge RAMPortGraph RAMPortGenerator
 RAMPortGeneratorTable PRAMMergeCompiler PRAMVerifierBase.

Definition bound roots:=PRAMMergeCompiler.budget(RAMPortGeneratorTable.bound roots).
Theorem signature roots:Forall sealed roots->
 rules_well_formed PRAMVerifierBase.positive PRAMVerifierBase.aux(PRAMVerifierBase.table roots)(bound roots).
Proof.
 intros Keys;apply (PRAMMergeCompiler.rules send read identified);auto using shared_p,shared_a,RAMPortGeneratorTable.signature.
Qed.
Theorem support roots:Forall sealed roots->forall p n g,PRAMVerifierBase.table roots p n=Some g->
 In p(PRAMVerifierBase.names roots)/\In n(PRAMVerifierBase.names roots).
Proof.
 intros Keys;apply (PRAMMergeCompiler.finite send read identified);intros p n g R.
 exact(proj2(RAMPortGeneratorTable.every_row roots p n g Keys R)).
Qed.
