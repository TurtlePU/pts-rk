(** Price of the particular signed syntax constructed by contextual lifting.
    M bounds the exponent queried by the source-proof induction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticDigitBounds
 ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticNumeralDeductions ArithmeticSuccessorDeductions
 ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticTypedVariable
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairDeductions.
From ManuscriptPassCertificateCost Require Double Physical Nested.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation steps:=Storage.steps.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation le G a b:=(derives G(Le a b)).
Definition base d h:=Add d(Mul(numeral 16)h).
Definition limit d h:=Q(steps 24(base d h)).
Lemma limit_ren d h f:rn f(limit d h)=limit(rn f d)(rn f h). Proof. reflexivity. Qed.
Lemma limit_sub d h f:subst_term f(limit d h)=limit(subst_term f d)(subst_term f h). Proof. reflexivity. Qed.
Definition cost d m e w:=BAll m(Imp(Le(sh e)(Q(Var 0)))(Le(sh w)(limit(sh d)(Var 0)))).
Lemma cost_ren d m e w f:rename_formula f(cost d m e w)=cost(rn f d)(rn f m)(rn f e)(rn f w).
Proof. unfold cost,BAll;cbn [rename_formula];rewrite limit_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma cost_sub d m e w f:subst_formula f(cost d m e w)=cost(subst_term f d)(subst_term f m)(subst_term f e)(subst_term f w).
Proof. unfold cost,BAll;cbn [subst_formula];rewrite limit_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma use G d m e w h (P:derives G(cost d m e w))(cap:le G h m)(raw:le G e(Q h)):le G w(limit d h).
Proof. pose proof(all_elim _ _ h P)as p;unfold inst in p;cbn [subst_formula subst_term replace_zero]in p;
 unfold limit,base in p;cbn [Q Storage.steps subst_term replace_zero]in p;rewrite !instantiate_shift_term in p.
 exact(imp_elim _ _ _(imp_elim _ _ _ p cap)raw). Qed.
Lemma intro_cost G d m e w
 (go:forall J f,TypingViews.moves G J f->forall h,le J h(rn f m)->le J(rn f e)(Q h)->le J(rn f w)(limit(rn f d)h)):
 derives G(cost d m e w).
Proof. apply all_intro,imp_intro,imp_intro;apply(go _ S);[intros A P;do 2 apply under;apply renaming,P|apply under,here|apply here]. Qed.
Lemma raw G d h:le G h(base d h).
Proof. eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality;[eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|].
 apply ArithmeticProductComparison.left_monotone;exact(ArithmeticNumeralDeductions.order 16 1 ltac:(lia) G). Qed.
Lemma advance G d h :derives G(Eq(limit d(Succ h))(Q(steps 16(steps 24(base d h))))).
Proof. unfold limit;do 2 apply exponential;do 24 apply successor.
 unfold base;eapply transitivity;[apply addition_right,arithmetic,multiplication_successor|].
 eapply transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|apply Double.append]. Qed.
Lemma atom_room G tag b:le G(atom tag)(Q(steps 3 b)).
Proof. eapply transitive;[|apply Double.tiny];apply ArithmeticNumeralDeductions.order;pose proof(tag_bound tag);lia. Qed.
Definition plugged (k:nat) (tag:tag) side t:=if Nat.eqb k 0 then binary tag t side else binary tag side t.
Lemma leaf G k root shell d m side x (sr:le G side(Q d)):
 derives G(cost d m (unary root x)(unary root(plugged k shell side x))).
Proof.
 apply intro_cost;intros J f mv h _ src. rewrite ArithmeticArgumentPruning.unary_rename in src.
 unfold plugged;destruct (Nat.eqb k 0);rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;
 unfold limit;pose(b:=base(rn f d)h);fold b.
 all:assert(X:le J(rn f x)(Q(steps 3 b))).
 all:try (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|];
       eapply transitive;[exact src|]; eapply transitive;[apply Double.mono,raw|apply Double.bump]).
 all:assert(S:le J(rn f side)(Q(steps 3 b))) by
   (eapply transitive;[exact(mv _ sr)|];eapply transitive;[apply Double.mono,ArithmeticAdditionCancellation.extend_right|apply Double.bump]).
 all:apply (Double.join J(steps 17 b));[eapply transitive;[apply atom_room|apply (Double.bump 14)]|].
 all:apply (Double.join J(steps 10 b));[eapply transitive;[apply atom_room|apply (Double.bump 7)]|].
 all:apply (Double.join J(steps 3 b));assumption.
Qed.
Lemma rebuild G d m e x w v (binary_case:bool)
 (one:derives G(cost d m e w))(two:derives G(cost d m x v)):
 derives G(cost d m (if binary_case then binary ETrans e x else unary ESym e)
                 (if binary_case then binary ETrans w v else unary ESym w)).
Proof.
 apply intro_cost;intros J f mv h cap src.
 pose proof(mv _ one)as L;pose proof(mv _ two)as R;rewrite cost_ren in L,R.
 destruct binary_case;[rewrite ArithmeticBinaryConstructors.binary_rename in *|rewrite ArithmeticArgumentPruning.unary_rename in *].
 all:eapply (Nested.peel _ _ _ _ _ src);intros K g mo j he _ child.
 all:pose proof(mo _ L)as L';rewrite cost_ren in L';pose proof(mo _ R)as R';rewrite cost_ren in R'.
 all:assert(cp:le K j(rn g(rn f m)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor; eapply right_equality;[apply symmetry;exact he|apply reflexive]|exact(mo _ cap)]).
 all:cbn [rename_formula];first[rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename].
 all:eapply right_equality with(t:=Q(steps 16(steps 24(base(rn g(rn f d))j)))).
 all:try (eapply transitivity;[apply symmetry,advance|unfold limit,base;do 2 apply exponential;do 24 apply successor;apply addition_right,multiplication_right,symmetry,he]).
 - rewrite ArithmeticCallSyntax.pair_rename in child.
   pose(A:=use _ _ _ _ _ j L' cp(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.left_bound _ _ _))child)).
   pose(B:=use _ _ _ _ _ j R' cp(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound _ _ _))child)).
   pose(b:=steps 24(base(rn g(rn f d))j)).
   eapply transitive;[|apply(Double.bump 2 K(steps 14 b))].
   apply(Double.join K(steps 7 b));[eapply transitive;[apply atom_room|apply(Double.bump 4)]|exact(Double.join K b _ _ A B)].
 - pose(A:=use _ _ _ _ _ j L' cp child);pose(b:=steps 24(base(rn g(rn f d))j)).
   eapply transitive;[|apply(Double.bump 9 K(steps 7 b))].
   apply(Double.join K b);[exact(atom_room K ESym(steps 21(base(rn g(rn f d))j)))|exact A].
Qed.
Print Assumptions leaf.
Print Assumptions rebuild.
