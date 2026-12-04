(** Allocate the cap and label tables in a supplied raw receiver, or allocate
    all three when the incoming tables have independent widths. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks
 ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions
 ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainSyntax ArithmeticEquality.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptProbeTelescope Require ProbeSetup.
From ManuscriptProbeEntry Require ProbeApplication ProbeRaw.
From ManuscriptProbeSeed Require Export Seed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term. Local Abbreviation rn:=rename_term.
Local Abbreviation cap X:=(ArithmeticFiniteSetActions.capacity(Succ X)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition source z W R V D L K c s h c0:=And(model W R(Succ W))(And(DegreeCaps.table V W R D)
 (And(CertificateLabels.model L K)(And(Le W z)(And(Le V z)(And(Le L z)(input W R V D L K c s h c0)))))).
Definition base W V L:=Add W(Add V L).
Lemma provided G W R V D L K c s h c0 (raw:derives G(model W R(Succ W)))(caps:derives G(DegreeCaps.table V W R D))
 (labels:derives G(CertificateLabels.model L K))(old:derives G(input W R V D L K c s h c0)):
 derives G(source(base W V L)W R V D L K c s h c0).
Proof. apply and_intro;[exact raw|apply and_intro;[exact caps|apply and_intro;[exact labels|]]].
 apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply and_intro;[|apply and_intro;[|exact old]]].
 - eapply transitive with(t:=Add V L);[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive with(t:=Add V L);apply ArithmeticDigitBounds.extend_left.
Qed.
Lemma cap_ren V W R D f:rename_formula f(DegreeCaps.table V W R D)=DegreeCaps.table(rn f V)(rn f W)(rn f R)(rn f D).
Proof. unfold DegreeCaps.table;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma label_ren V H f:rename_formula f(CertificateLabels.model V H)=CertificateLabels.model(rn f V)(rn f H).
Proof. unfold CertificateLabels.model;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma input_ren W R V D L K c s h c0 f:rename_formula f(input W R V D L K c s h c0)=
 input(rn f W)(rn f R)(rn f V)(rn f D)(rn f L)(rn f K)(rn f c)(rn f s)(rn f h)(rn f c0).
Proof. unfold input,DegreeCaps.cap,CertificateLabels.row;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma source_ren z W R V D L K c s h c0 f:rename_formula f(source z W R V D L K c s h c0)=
 source(rn f z)(rn f W)(rn f R)(rn f V)(rn f D)(rn f L)(rn f K)(rn f c)(rn f s)(rn f h)(rn f c0).
Proof. unfold source;cbn [rename_formula];rewrite model_rename,cap_ren,label_ren,input_ren;reflexivity. Qed.
Lemma width_ren z f:rn f(floor z)=floor(rn f z).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma table_room G z:fit G(it 520 z)(cap(floor z)).
Proof. pose proof(ArithmeticTermTowerBounds.expression_bound (cap(Var 0)) G(fun _=>floor z)(floor z)(fun _=>reflexive _ _))as B.
 eapply transitive;[exact B|apply(ArithmeticTermTowerBounds.height_monotone _ 8);vm_compute;lia]. Qed.
Definition entry U P X B J c s h c0:=And(model U P(Succ U))(And(DegreeCaps.table X U P B)
 (And(CertificateLabels.model X J)(rows U P X B X J c s h c0))).
Definition labelled U P X B c s h c0:=BEx(cap X)(entry(sh U)(sh P)(sh X)(sh B)(Var 0)(sh c)(sh s)(sh h)(sh c0)).
Definition result U P X c s h c0:=BEx(cap X)(labelled(sh U)(sh P)(sh X)(Var 0)(sh c)(sh s)(sh h)(sh c0)).
Definition allocated X c s h c0:=BEx(cap X)(result(sh X)(Var 0)(sh X)(sh c)(sh s)(sh h)(sh c0)).
Local Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in take r].
Local Ltac raised d:=try unfold fit;let h:=fresh in lazymatch type of d with derives _ ?F=>
 match goal with |-derives ?J _=>assert(h:derives J (shift_formula F)) by (apply under;apply(ArithmeticBoundedQuantifierBlocks.push 1);exact d) end end;
 unfold shift_formula in h;rewrite ?source_ren,?model_rename,?cap_ren in h;cbn [rename_formula rename_term] in h;
 rewrite ?width_ren in h;exact h.
Local Lemma store G z W R V D L K U P X B c s h c0 (M:derives G(source z W R V D L K c s h c0))
 (raw:derives G(model U P(Succ U)))(caps:derives G(DegreeCaps.table X U P B))(u:fit G U(floor z))(x:fit G X(floor z)):
 derives G(labelled U P X B c s h c0).
Proof.
 unfold fit in u,x;unfold labelled;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(CertificateLabels.build G X)].
 match goal with |-derives ?J _=>assert(S:derives J(source(sh z)(sh W)(sh R)(sh V)(sh D)(sh L)(sh K)(sh c)(sh s)(sh h)(sh c0)))by(raised M) end.
 apply and_intro;[raised raw|apply and_intro;[raised caps|apply and_intro;[apply here|]]].
 eapply(from_models _ (sh z)(sh W)(sh R)(sh V)(sh D)(sh L)(sh K));
 [take S|take S|take S|raised raw|raised caps|apply here|take S|take S|take S|raised u|raised x|raised x|take S].
Qed.
Theorem at_raw G z W R V D L K U P X c s h c0 (M:derives G(source z W R V D L K c s h c0))
 (raw:derives G(model U P(Succ U)))(u:fit G U(floor z))(x:fit G X(floor z)):
 derives G(result U P X c s h c0).
Proof.
 unfold fit in u,x;unfold result;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(DegreeCaps.build G X U P)].
 eapply(store _ (sh z)(sh W)(sh R)(sh V)(sh D)(sh L)(sh K));first[raised M|raised raw|apply here|raised u|raised x].
Qed.
Theorem construct G W R V D L K c s h c0 (raw:derives G(model W R(Succ W)))(caps:derives G(DegreeCaps.table V W R D))
 (labels:derives G(CertificateLabels.model L K))(old:derives G(input W R V D L K c s h c0)):
 derives G(allocated(floor(base W V L))c s h c0).
Proof.
 pose proof(provided _ _ _ _ _ _ _ _ _ _ _ raw caps labels old)as M.
 unfold allocated;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(ArithmeticOriginalModelExistence.exists_model G(floor(base W V L))(Succ(floor(base W V L))))].
 eapply(at_raw _ (sh(base W V L))(sh W)(sh R)(sh V)(sh D)(sh L)(sh K));first[raised M|apply here|unfold sh;rewrite width_ren;apply reflexive].
Qed.
(** Reuse the raw receiver selected by the oldest-probe allocation. *)
Theorem at_probe G z W R V D L K c s h c0 V0 H0 W0 R0 X P T
 (M:derives G(source z W R V D L K c s h c0))
 (ready:derives G(ProbeSetup.ready(ProbeSetup.params V0 H0 W0 R0 X P T)c s))
 (fits:fit G(Add V0 W0)z):
 derives G(result(ProbeSetup.receiver V0 W0)P(ProbeSetup.receiver V0 W0)c s h c0).
Proof.
 pose proof(and_left _ _ _ (and_left _ _ _ ready)) as tables.
 assert(room:fit G(ProbeSetup.receiver V0 W0)(floor z)).
 { eapply transitive;[exact(at_setup G V0 W0 z fits)|apply ArithmeticTermTowerBounds.increasing]. }
 eapply at_raw;[exact M|take tables|exact room|exact room].
Qed.
Print Assumptions at_raw.
Print Assumptions construct.
Print Assumptions at_probe.
