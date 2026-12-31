From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange PRAMStencil PRAMWireGrade PRAMStencilBudget PRAMGeneratorRates
 RAMStencilGrade RAMScalarAvailable RAMStencilFunding PRAMSourceTape NetFullSource NetPipelineBudget NetFullSourceGrade.
Import ListNotations.
Lemma empty_prefix j:prefix_mass j []=1.
Proof. destruct j;reflexivity. Qed.
Theorem tape_size q flags:graded flags q=true->linear q=true->
 exists F,polynomial F /\ forall k f,length f<=length flags->fields flags k f->agents(build q f [])<=F k.
Proof.
 intros G L;destruct(funding q flags G) as [A [P Ready]];exists(fun k=>material q (A k)+uses q).
 split;[apply poly_add;auto using material_rate,poly_const|];intros k f Len Vs.
 pose proof(bounded_output q L f [] (A k) (funded_numeric _ _ _ _ (Ready _ _ Len Vs))) as R;rewrite empty_prefix in R;lia.
Qed.
Lemma input_fields words bits k:words<2^k->bits<=k->fields input_flags k [words/4;words;bits].
Proof.
 intros W B [|[|[|i]]];cbn [input_flags nth];try now apply narrow_result.
 - split;[pose proof(Nat.div_mod words 4 ltac:(lia));lia|discriminate].
 - split;[exact W|discriminate].
 - destruct i;apply narrow_result;lia.
Qed.
Theorem physical_source_size mode:exists F,polynomial F /\forall k words bits,words<2^k->bits<=k->
 agents(commands(raw mode words bits))<=F k.
Proof.
 destruct(tape_size _ _ (graded_source mode)(linear_source mode)) as [F [P Size]];exists F;split;[exact P|].
 intros k words bits W B;rewrite <-(full_source mode words bits [] []);apply Size;[reflexivity|now apply input_fields].
Qed.
