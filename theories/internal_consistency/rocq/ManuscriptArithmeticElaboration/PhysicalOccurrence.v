(** A bounded, internal transitive closure of literal pair projections.
    Test all subsets of the finite carrier which are closed under projections.
    The interval proof uses EA finite Separation on x <= the initial root. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticDomainSyntax
 ArithmeticFiniteSets ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits
 ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticLocalAssignments ArithmeticDigitSubstitution ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses
 ArithmeticSubstitutionComposition ArithmeticInductionSyntax ArithmeticClauseAssignments ArithmeticFormulaActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=subst_term.
Local Abbreviation sh:=shift_term.
Definition split_at W T a b := Imp (Le (pair_term a b) W)
 (Imp (member T (pair_term a b)) (And (member T a) (member T b))).
Definition closed W T := ArithmeticBoundedQuantifierBlocks.alls 2 W
 (split_at (up 2 W) (up 2 T) (Var 1) (Var 0)).
Definition at_set W T c x := Imp (closed W T) (Imp (member T c) (member T x)).
Definition occurs W c x := BAll (capacity (Succ W)) (at_set (sh W) (Var 0) (sh c) (sh x)).
Lemma split_sub W T a b s:subst_formula s(split_at W T a b)=split_at(sub s W)(sub s T)(sub s a)(sub s b).
Proof. unfold split_at;cbn[subst_formula];rewrite !member_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma closed_sub W T s:subst_formula s(closed W T)=closed(sub s W)(sub s T).
Proof. unfold closed;rewrite ArithmeticUniversalBlocks.block_subst,split_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_sub W T c x s:subst_formula s(at_set W T c x)=at_set(sub s W)(sub s T)(sub s c)(sub s x).
Proof. unfold at_set;cbn[subst_formula];rewrite closed_sub,!member_subst;reflexivity. Qed.
Lemma occurs_sub W c x s:subst_formula s(occurs W c x)=occurs(sub s W)(sub s c)(sub s x).
Proof. unfold occurs,BAll;cbn[subst_formula];rewrite at_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma occurs_ren W c x f:rename_formula f(occurs W c x)=occurs(rn f W)(rn f c)(rn f x).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,occurs_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma small W c x:bounded(occurs W c x).
Proof. unfold occurs,at_set,closed,split_at;repeat first[apply bounded_all|apply ArithmeticBoundedQuantifierBlocks.alls_bounded|
 apply bounded_imp|apply bounded_and|apply ArithmeticBoundedDigits.digit_bounded|constructor]. Qed.

Lemma use_set G W T c x (P:derives G(occurs W c x)) (B:derives G(Le T(capacity(Succ W))))
 (C:derives G(closed W T)) (root:derives G(member T c)):derives G(member T x).
Proof.
 pose proof(all_elim _ _ T P)as a;unfold inst in a;cbn[subst_formula] in a.
 rewrite at_sub,!instantiate_shift_term in a.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ a B) C) root).
Qed.
Lemma components G W T a b (C:derives G(closed W T)) (B:derives G(Le(pair_term a b)W))
 (P:derives G(member T(pair_term a b))):derives G(And(member T a)(member T b)).
Proof.
 pose(z:=fun i=>nth i[b;a]Zero).
 assert (L:forall i,i<2 -> derives G(Le(z i)W)).
 { intros [|[|i]] h;try lia;unfold z;cbn[nth];eapply transitive;[|exact B| |exact B];
   apply ArithmeticCallBounds.forget_successor;first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]. }
 pose proof(ArithmeticUniversalBlocks.assigned 2 _ _ _ z L C)as H;rewrite split_sub,!ArithmeticLocalAssignments.assign_up in H.
 exact(imp_elim _ _ _ (imp_elim _ _ _ H B) P).
Qed.
Lemma root G W c:derives G(occurs W c c).
Proof. apply all_intro,imp_intro,imp_intro,imp_intro,here. Qed.
Lemma children G W c a b (hit:derives G(occurs W c (pair_term a b))) (fit:derives G(Le(pair_term a b)W)):
 derives G(And(occurs W c a)(occurs W c b)).
Proof.
 apply and_intro;apply all_intro,imp_intro,imp_intro,imp_intro.
 all:pose proof(renaming _ _ S hit)as h;rewrite occurs_ren,ArithmeticCallSyntax.pair_rename in h;
 pose proof(renaming _ _ S fit)as v;cbn[rename_formula] in v;rewrite ArithmeticCallSyntax.pair_rename in v;
 match goal with |- derives ?J _=> pose(parent:=use_set J _ (Var 0) _ _ ltac:(do 3 apply under;exact h)
 ltac:(do 2 apply under;apply here) ltac:(apply under,here) ltac:(apply here));
 pose(both:=components J _ (Var 0) _ _ ltac:(apply under,here) ltac:(do 3 apply under;exact v) parent) end.
 - exact (and_left _ _ _ both).
 - exact (and_right _ _ _ both).
Qed.

Definition interval W c T:=realizes (Le(Var 0)(sh c)) T (Succ W).
Lemma interval_ren W c T f:rename_formula f(interval W c T)=interval(rn f W)(rn f c)(rn f T).
Proof. unfold interval;rewrite realizes_rename;cbn[rename_formula];rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma row G W c T x (s:derives G(interval W c T)) (b:derives G(Le x W)):
 derives G(Iff(member T x)(Le x c)).
Proof. pose proof(use_member _ _ _ _ x s (ArithmeticSuccessorDeductions.successor_monotone _ _ _ b))as q.
 unfold inst in q;cbn[subst_formula]in q;rewrite instantiate_shift_term in q;exact q. Qed.
Lemma interval_closed G W c T (s:derives G(interval W c T)):derives G(closed W T).
Proof.
 pose proof(ArithmeticBoundedQuantifierBlocks.push 2 W G _ s)as S;unfold ArithmeticQuantifierBlocks.raise in S;rewrite interval_ren in S.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 match goal with |- derives ?J _=>pose(data:=ltac:(do 2 apply under;exact S):derives J _);
 pose(address:=ltac:(apply under,here):derives J(Le(pair_term(Var 1)(Var 0))(up 2 W)));
 pose(value:=imp_elim _ _ _ (and_left _ _ _ (row _ _ _ _ _ data address)) (here _ _)) end.
 apply and_intro.
 all:eapply imp_elim;[eapply and_right;eapply row;[exact data|eapply transitive;[|exact address]]|eapply transitive;[|exact value]];
 apply ArithmeticCallBounds.forget_successor;first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound].
Qed.
Lemma inserted c:ArithmeticInductionSyntax.insert (Le (Var 0)(sh c))=Le (Var 0)(sh(sh c)).
Proof. unfold ArithmeticInductionSyntax.insert;cbn[rename_formula];rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Theorem below_root G W c x (root_room:derives G(Le c W))(leaf_room:derives G(Le x W))
 (p:derives G(occurs W c x)):derives G(Le x c).
Proof.
 eapply ex_elim;[exact(ArithmeticFiniteSets.separation G (Le(Var 0)(sh c))(Succ W) ltac:(constructor))|].
 match goal with |- derives (?F::?J) _ => pose(raw:=here J F);
 assert(s:derives(F::J)(interval(sh W)(sh c)(Var 0)))by
 (unfold interval;rewrite <-inserted;exact (and_right _ _ _ raw)) end.
 pose proof(renaming _ _ S p)as moved;rewrite occurs_ren in moved.
 lazymatch goal with |-derives (?F::_) _=>pose (r:=under _ F _ (renaming _ _ S root_room));pose(l:=under _ F _ (renaming _ _ S leaf_room)) end.
 eapply imp_elim;[eapply and_left;exact(row _ _ _ _ _ s l)|].
 apply(use_set _ _ (Var 0) _ _ (under _ _ _ moved) (and_left _ _ _ raw) (interval_closed _ _ _ _ s)).
 eapply imp_elim;[eapply and_right;exact(row _ _ _ _ _ s r)|apply reflexive].
Qed.
Print Assumptions root.
Print Assumptions children.
Print Assumptions below_root.
