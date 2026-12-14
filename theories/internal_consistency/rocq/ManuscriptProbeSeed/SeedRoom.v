(** Fixed-height payment for the literal fresh-variable application. *)
From Stdlib Require Import List Lia Arith.Compare_dec.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
From ManuscriptProbeTelescope Require ProbeSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition floor z:=it 512 z.
Definition local z:=Workspace.price z.
Definition fit G b t:=derives G(Le t b).
Definition regs (xs:list term)i:=nth i xs Zero.
Lemma small G b xs: (forall i,i<length xs->fit G b(regs xs i))->Workspace.small G(regs xs)b.
Proof. intros F j;destruct (lt_dec j(length xs));[apply F,l|unfold regs;rewrite nth_overflow by lia;apply zero]. Qed.
Lemma valid G z t (B:fit G z t):fit G(local z)t.
Proof. eapply transitive;[exact B|apply ArithmeticTermTowerBounds.increasing]. Qed.
Lemma symbols G z: (fit G(local z)(nc 0)*fit G(local z)ProbeRaw.fresh*
 fit G(local z)ProbeRaw.U*fit G(local z)(node CVar[nc 0]))%type.
Proof.
 repeat split;match goal with |-fit _ _ ?t=>change(derives G(Le(subst_term(fun _=>Zero)t)(Workspace.price z)));
 apply Workspace.pay;[vm_compute;lia|intro;apply zero] end.
Qed.
Lemma head G z op xs (L:length xs<=4)(B:Workspace.small G (regs xs)(local z)):
 fit G(floor z)(invoke op xs).
Proof.
 pose(t:=invoke op (map Var(seq 0(length xs)))).
 assert(height:ArithmeticTermTowerBounds.height t<=256).
 { unfold t;destruct xs as [|v [|w [|x [|y [|j rest]]]]];try (cbn in L;lia);destruct op;vm_compute;lia. }
 pose proof(Workspace.pay G t (regs xs)(local z) height B) as h.
 unfold t in h;rewrite ArithmeticCallSyntax.invoke_subst,map_map in h.
 replace (map(fun i=>subst_term(regs xs)(Var i))(seq 0(length xs)))with xs in h;[exact h|].
 destruct xs as [|v [|w [|x [|y [|j rest]]]]];try reflexivity;cbn in L;lia.
Qed.
Lemma app G z t (B:fit G z t):fit G(local z)(ap t ProbeRaw.fresh).
Proof.
 pose(a:=fun _ :nat=>t).
 pose proof(Workspace.pay G (ap(Var 0)ProbeRaw.fresh)a z ltac:(vm_compute;lia)(fun _=>B))as P.
 unfold ap in P;rewrite ArithmeticContextInsertionSyntax.binary_subst in P;exact P.
Qed.
Lemma cert G z c s (C:fit G z c)(S:fit G z s):fit G(local z)(ProbeApplication.certificate c s).
Proof.
 pose(a:=regs[c;s]);assert(sm:Workspace.small G a z).
 { apply small;intros [|[|j]] lt;[exact C|exact S|cbn in lt;lia]. }
 pose proof(Workspace.pay G (ProbeApplication.certificate(Var 0)(Var 1))a z ltac:(vm_compute;lia)sm) as p.
 unfold ProbeApplication.certificate,node in p;rewrite ArithmeticTypedVariable.unary_subst,TypingRows.codes_sub in p;exact p.
Qed.
Lemma at_setup G V W z (B:fit G(Add V W)z):fit G(ProbeSetup.middle V W)(floor z).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.monotone,B|apply ArithmeticTermTowerBounds.height_monotone;lia]. Qed.
