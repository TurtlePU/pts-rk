From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticTermTowerBounds ArithmeticNumericFiniteModel ArithmeticArgumentPruning ArithmeticNumericEnvelopes ArithmeticPairSquaring ArithmeticSourceModelWitnesses.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import Workspace RawViews.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSourceCoherence Require Untagged UntaggedNodes UntaggedView.
From ManuscriptUntaggedErasure Require Import Window Services ChurchScope ErasureStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
From ManuscriptUntaggedErasure Require Erasure.
From ManuscriptArithmeticTyping Require TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticQuantifierBlocks
 ArithmeticDigitSubstitution ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticDomainSyntax ArithmeticNaturalTotality.
Local Abbreviation st:=subst_term. Local Abbreviation sh:=shift_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition observed U P K n x v w:=And(fact K(Succ U)Code[n;v;w])(And(sc U P n w)(Storage.paid x w)).
Definition witness U P K n x v:=BEx U(observed(sh U)(sh P)(sh K)(sh n)(sh x)(sh v)(Var 0)).
Definition in_raw U P n x v:=BEx(cap(Succ U))(And(TypingProgram.model(sh U)(sh P)(Succ(sh U))(Var 0))
 (witness(sh U)(sh P)(Var 0)(sh n)(sh x)(sh v))).
Definition packet U n x v:=BEx(cap(Succ U))(And(old(sh U)(Var 0))(in_raw(sh U)(Var 0)(sh n)(sh x)(sh v))).
Lemma observed_sub U P K n x v w f:subst_formula f(observed U P K n x v w)=
 observed(st f U)(st f P)(st f K)(st f n)(st f x)(st f v)(st f w).
Proof. unfold observed,sc,Storage.paid,Storage.exponent;cbn [subst_formula];rewrite !fact_subst,ArithmeticNaturalTotality.envelope_subst;
 cbn [subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma witness_sub U P K n x v f:subst_formula f(witness U P K n x v)=
 witness(st f U)(st f P)(st f K)(st f n)(st f x)(st f v).
Proof. unfold witness,BEx;cbn [subst_formula];rewrite observed_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma in_raw_sub U P n x v f:subst_formula f(in_raw U P n x v)=in_raw(st f U)(st f P)(st f n)(st f x)(st f v).
Proof. unfold in_raw,BEx,TypingProgram.model;cbn [subst_formula];rewrite witness_sub,ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst,!ArithmeticDigitSubstitution.lift_shift;cbn [subst_term];rewrite ?ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma packet_sub U n x v f:subst_formula f(packet U n x v)=packet(st f U)(st f n)(st f x)(st f v).
Proof. unfold packet,BEx,old;cbn [subst_formula];rewrite in_raw_sub,ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticDigitSubstitution.lift_shift;cbn [subst_term];rewrite ?ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma width_ren W V f:rn f(width W V)=width(rn f W)(rn f V).
Proof. rewrite <-ArithmeticSubstitutionComposition.term_variables,width_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma in_raw_ren U P n x v f:rename_formula f(in_raw U P n x v)=in_raw(rn f U)(rn f P)(rn f n)(rn f x)(rn f v).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,in_raw_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma packet_ren U n x v f:rename_formula f(packet U n x v)=packet(rn f U)(rn f n)(rn f x)(rn f v).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,packet_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma store_six G U P K n x v (bound:derives G(Le K(cap(Succ U))))(six:derives G(TypingProgram.model U P(Succ U)K))
 (ok:derives G(witness U P K n x v)):derives G(in_raw U P n x v).
Proof. apply(ex_intro _ _ K);unfold inst;cbn [subst_formula];rewrite witness_sub;
 unfold TypingProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst,
 !instantiate_shift_term;cbn [subst_term];rewrite ?instantiate_shift_term;exact(and_intro _ _ _ bound(and_intro _ _ _ six ok)). Qed.
Lemma store_raw G U P n x v (bound:derives G(Le P(cap(Succ U))))(raw:derives G(old U P))
 (ok:derives G(in_raw U P n x v)):derives G(packet U n x v).
Proof. apply(ex_intro _ _ P);unfold inst;cbn [subst_formula];unfold old;rewrite in_raw_sub,ArithmeticHornModelSubstitution.original_model_subst,
 !instantiate_shift_term;cbn [subst_term];rewrite ?instantiate_shift_term;exact(and_intro _ _ _ bound(and_intro _ _ _ raw ok)). Qed.
Local Lemma at_raw G W R V H n x v P (src:derives G(old W R))(tags:derives G(Untagged.table V H))
 (scope:derives G(sc W R n x))(row:derives G(Untagged.row V H x v))(md:derives G(old(width W V)P)):
 derives G(in_raw(width W V)P n x v).
Proof.
 pose(U:=width W V).
 eapply ex_elim;[exact(TypingProgram.build G U P(Succ U))|].
 match goal with |- derives (?D::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G D);pose(h:=here J D)end.
 unfold shift_formula;rewrite in_raw_ren,width_ren.
 pose proof(m _ src)as raw0;unfold old in raw0;rewrite model_rename in raw0.
 pose proof(m _ tags)as tag0;rewrite UntaggedView.table_ren in tag0.
 pose proof(m _ scope)as sc0;rewrite sc_ren in sc0.
 pose proof(m _ row)as row0;rewrite UntaggedView.row_ren in row0.
 pose proof(m _ md)as raw1;unfold old in raw1;rewrite model_rename in raw1;unfold U in *;rewrite width_ren in raw1.
 pose proof(l _ _ _ h)as bound;pose proof(r _ _ _ h)as six.
 match type of bound with derives ?J _ => change(derives J (Le(Var 0)(cap(Succ(sh(width W V))))))in bound end;unfold sh in bound;rewrite width_ren in bound.
 match type of six with derives ?J _ => change(derives J (TypingProgram.model(sh(width W V))(sh P)(Succ(sh(width W V)))(Var 0)))in six end;unfold sh in six;rewrite width_ren in six.
 apply(store_six _ _ _ (Var 0) _ _ _ bound six).
 exact(Erasure.from_rows _ _ _ _ _ _ _ _ _ _ _ _ raw0 tag0 raw1 six(reflexive _ _)(reflexive _ _)sc0 row0).
Qed.
Theorem construct G W R V H n x v (src:derives G(old W R))(tags:derives G(Untagged.table V H))
 (scope:derives G(sc W R n x))(row:derives G(Untagged.row V H x v)):derives G(packet(width W V)n x v).
Proof.
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G(width W V)(Succ(width W V)))|].
 match goal with |- derives (?D::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G D);pose(h:=here J D)end.
 unfold shift_formula;rewrite packet_ren,width_ren.
 pose proof(m _ src)as raw0;unfold old in raw0;rewrite model_rename in raw0.
 pose proof(m _ tags)as tag0;rewrite UntaggedView.table_ren in tag0.
 pose proof(m _ scope)as sc0;rewrite sc_ren in sc0.
 pose proof(m _ row)as row0;rewrite UntaggedView.row_ren in row0.
 pose proof(l _ _ _ h)as bound;pose proof(r _ _ _ h)as raw1.
 match type of bound with derives ?J _ => change(derives J (Le(Var 0)(cap(Succ(sh(width W V))))))in bound end;unfold sh in bound;rewrite width_ren in bound.
 match type of raw1 with derives ?J _ => change(derives J (old(sh(width W V))(Var 0)))in raw1 end;unfold sh in raw1;rewrite width_ren in raw1.
 apply(store_raw _ _ (Var 0) _ _ _ bound raw1).
 exact(at_raw _ (sh W)(sh R)(sh V)(sh H)(sh n)(sh x)(sh v)(Var 0) raw0 tag0 sc0 row0 raw1).
Qed.
Theorem fixed_height G W V z (w:derives G(Le W z))(v:derives G(Le V z)):derives G(Le(width W V)(it 576 z)).
Proof.
 change(derives G(Le(it 512(base W V))(it 512(it 64 z)))).
 apply ArithmeticTermTowerBounds.monotone;pose(a:=fun i=>nth i[W;V]Zero).
 pose proof(ArithmeticTermTowerBounds.expression_bound(base(Var 0)(Var 1)) G a z ltac:(
 intros [|[|j]];[exact w|exact v|destruct j;apply zero]))as h.
 rewrite base_sub in h;eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 7
 (Imp(old(Var 6)(Var 5))(Imp(Untagged.table(Var 4)(Var 3))
  (Imp(sc(Var 6)(Var 5)(Var 2)(Var 1))(Imp(Untagged.row(Var 4)(Var 3)(Var 1)(Var 0))
  (packet(width(Var 6)(Var 4))(Var 2)(Var 1)(Var 0)))))).
Theorem universal:derives [] sentence.
Proof. do 7 apply all_intro;do 4 apply imp_intro;eapply construct;
 [do 3 apply under|do 2 apply under|apply under|];apply here. Qed.
Print Assumptions construct.
Print Assumptions fixed_height.
Print Assumptions universal.
