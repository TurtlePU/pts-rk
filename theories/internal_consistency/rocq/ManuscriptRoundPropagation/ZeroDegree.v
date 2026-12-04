(** Literal degree zero cannot fire a link. Induction over the physical
    subject then gives zero total contractions for an arbitrary pair. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax
 ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticStrongInduction
 ArithmeticPrefixRules ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows LinkFunction Workspace.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptPassLabels Require ZeroPass.
From PTSrk.SelfConsistency Require Import ArithmeticMaximumFunctionality ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Lemma link_count G V W R H d s h u v x y c (M:derives G(table V W R H))(raw:derives G(model W R(Succ W)))
 (P:derives G(link V H d s h u v x y c))(D:derives G(Eq d Zero)):derives G(Eq c Zero).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Children _ _ M P);intros k ok op J f a m E C rec O.
 destruct(PassRows.same k(compare hit))as [->|other].
 - pose proof(m _ raw)as rr;rewrite model_rename in rr.
   pose(B:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ rr (O 2 _ _ eq_refl)).
   apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply ArithmeticOrderDeductions.transitive;[exact(and_left _ _ _ B)|].
   eapply ArithmeticOrderDeductions.left_equality;[apply symmetry|apply ArithmeticOrderDeductions.zero].
   eapply transitivity;[exact C|exact(transitivity _ _ _ _ (E 0)(m _ D))].
 - assert(K:kept k=true)by(destruct k;try reflexivity;destruct k;try reflexivity;contradiction).
   destruct(kept_character _ a op K)as [_ [_ flag]]. pose proof(E 7)as F;rewrite flag in F;apply symmetry,F.
Qed.
Definition row V H s:=ArithmeticBoundedQuantifierBlocks.alls 5 V
 (Imp(pass(up 5 V)(up 5 H)(Var 4)(up 5 s)(Var 3)(Var 2)(Var 1)(Var 0))
 (Imp(Eq(Var 4)Zero)(Eq(Var 0)Zero))).
Definition property V H:=row(shift_term V)(shift_term H)(Var 0).
Definition prior V H s:=ArithmeticInductionSyntax.before(property V H)s.
Lemma row_sub V H s f:subst_formula f(row V H s)=row(subst_term f V)(subst_term f H)(subst_term f s).
Proof. unfold row,pass,pass_args;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren V H s f:rename_formula f(row V H s)=row(rn f V)(rn f H)(rn f s).
Proof. unfold row,pass,pass_args;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_term V H s:inst s(property V H)=row V H s.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H f:rename_formula(lift_rename f)(property V H)=property(rn f V)(rn f H).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H s f:rename_formula f(prior V H s)=prior(rn f V)(rn f H)(rn f s).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma read_row G V H d s h x y c (R:derives G(row V H s))(P:derives G(pass V H d s h x y c))
 (Z:derives G(Eq d Zero)):derives G(Eq c Zero).
Proof.
 pose(v:=fun i=>nth i [c;y;x;h;d] Zero).
 assert(B:forall i,i<5->derives G(Le(v i)V)).
 { intros [|[|[|[|[|i]]]]] hi;first[exact(field _ _ _ _ _ 5 P)|exact(field _ _ _ _ _ 4 P)|
   exact(field _ _ _ _ _ 3 P)|exact(field _ _ _ _ _ 2 P)|exact(field _ _ _ _ _ 0 P)|lia]. }
 pose proof(ArithmeticUniversalBlocks.assigned 5 G _ _ v B R)as Q;unfold pass,pass_args in Q;cbn [subst_formula]in Q;
 rewrite fact_subst in Q;cbn [map subst_term]in Q;rewrite !ArithmeticLocalAssignments.assign_up in Q.
 exact(imp_elim _ _ _ (imp_elim _ _ _ Q P) Z).
Qed.
Lemma child G V H root d s h x y c (I:derives G(prior V H root))(L:derives G(Le(Succ s)root))
 (P:derives G(pass V H d s h x y c))(Z:derives G(Eq d Zero)):derives G(Eq c Zero).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I L)as r;rewrite at_term in r;exact(read_row _ _ _ _ _ _ _ _ _ r P Z). Qed.
Lemma step G V W R H d s h x y c (M:derives G(table V W R H))(raw:derives G(model W R(Succ W)))
 (I:derives G(prior V H s))(P:derives G(pass V H d s h x y c))(Z:derives G(Eq d Zero)):derives G(Eq c Zero).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Tree _ _ M P);intros k ok op J f a m E C rec O.
 pose proof(m _ I)as ih;rewrite prior_ren in ih;pose proof(m _ M)as mm;rewrite table_ren in mm.
 pose proof(m _ raw)as rr;rewrite model_rename in rr.
 pose(z:=transitivity _ _ _ _ (E 0)(m _ Z)).
 eapply transitivity;[apply symmetry;exact(E 5)|]. destruct k;try discriminate.
 1,2:apply eq_reflexivity.
 - pose(l:=ArithmeticOrderDeductions.right_equality _ _ _ _ (E 1)(ArithmeticBinaryConstructors.second_bound J TLam(a 1)(a 2))).
   exact(child _ _ _ _ _ _ _ _ _ _ ih l (rec 0 _ _ eq_refl) z).
 - pose(l:=ArithmeticOrderDeductions.right_equality _ _ _ _ (E 1)(ArithmeticBinaryConstructors.first_bound J TApp(a 1)(a 2))).
   pose(r:=ArithmeticOrderDeductions.right_equality _ _ _ _ (E 1)(ArithmeticBinaryConstructors.second_bound J TApp(a 1)(a 2))).
   pose(F:=child _ _ _ _ _ _ _ _ _ _ ih l (rec 0 _ _ eq_refl) z).
   pose(U:=child _ _ _ _ _ _ _ _ _ _ ih r (rec 1 _ _ eq_refl) z).
   pose(L:=link_count _ _ _ _ _ _ _ _ _ _ _ _ _ mm rr (rec 2 _ _ eq_refl) z).
   eapply transitivity;[apply addition;[exact L|apply addition;[exact U|exact F]]|].
   eapply transitivity;[apply addition_right,arithmetic,addition_zero|apply arithmetic,addition_zero].
Qed.
Lemma all_rows G V W U H (M:derives G(table V W U H))(raw:derives G(model W U(Succ W))):derives G(All(property V H)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;
   [apply fact_bounded|repeat constructor]|].
 pose proof(renaming _ _ S M)as mm;rewrite table_ren in mm.
 pose proof(renaming _ _ S raw)as rr;rewrite model_rename in rr.
 apply all_intro,imp_intro.
 match goal with |-derives ?J _=>
 assert(ih:derives J(prior(rn S V)(rn S H)(Var 0)))by(unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here);
 pose proof(ArithmeticBoundedQuantifierBlocks.push 5 (rn S V) J _ (under _ _ _ mm))as m;
 pose proof(ArithmeticBoundedQuantifierBlocks.push 5 (rn S V) J _ (under _ _ _ rr))as r;
 pose proof(ArithmeticBoundedQuantifierBlocks.push 5 (rn S V) J _ ih)as i end.
 unfold ArithmeticQuantifierBlocks.raise in m,i,r;rewrite model_rename in r;rewrite table_ren in m;rewrite prior_ren in i.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply step;
 [apply under,under,m|apply under,under,r|apply under,under,i|apply under,here|apply here].
Qed.
Theorem count G V W R H d s h x y c (M:derives G(table V W R H))(raw:derives G(model W R(Succ W)))
 (P:derives G(pass V H d s h x y c))(Z:derives G(Eq d Zero)):derives G(Eq c Zero).
Proof. pose proof(all_elim _ _ s (all_rows _ _ _ _ _ M raw))as r;rewrite at_term in r;exact(read_row _ _ _ _ _ _ _ _ _ r P Z). Qed.
Print Assumptions count.
