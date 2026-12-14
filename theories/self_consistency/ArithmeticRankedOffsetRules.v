(** Local construction for arbitrary offset: every required field is
    bounded by the single destination scope and the original marked term. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNormalConstructors ArithmeticPairDeductions ArithmeticCallBounds ArithmeticScopeViews ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankStampShiftSyntax ArithmeticRankStampShiftInstall ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticOffsetShiftProgram ArithmeticRankedOffsetSyntax.
Module ArithmeticRankedOffsetRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedOffsetSyntax.ArithmeticRankedOffsetSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation width p:=(ArithmeticRankStampShiftSyntax.width (work p)).
Local Abbreviation mapping G k p s:=(ArithmeticRankedOccurrenceInduction.mapped G motive k p s).
Definition shape (a b:bool):=(if a then Binder b else Application b).
Definition out (p:fs) k s m u:=fact (p 5) (p 4) (s 0) m u (stamp k s) (grade k s) (flag k).
Lemma out_rename p k s m u f:rename_formula f (out p k s m u)=out (ren f p) k (ren f s) (rename_term f m) (rename_term f u).
Proof. unfold out;rewrite fact_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename;reflexivity. Qed.
Definition lift_setup G p K f (b:forall A,derives G A->derives K (rename_formula f A)) (M:setup G p):setup K (ren f p).
Proof. split;[exact (ArithmeticRankStampShiftInstall.lift G (work p) K f b (fst M))|pose proof (b _ (snd M)) as x;rewrite ArithmeticOffsetShiftProgram.model_rename in x;exact x]. Defined.
Record state G p k (s:fs):=State {
 models:setup G p;locals:forall j,j<arity k->derives G (Le (s j) (p 0));
 tests:derives G (constraints k s);witness:derives G (entry p (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k));
 children:mapping G k p s }.
Arguments models {G p k s} _.
Arguments locals {G p k s} _.
Arguments tests {G p k s} _.
Arguments witness {G p k s} _.
Arguments children {G p k s} _.
Definition lift G p k s K f (m:forall X,derives G X->derives K (rename_formula f X)) (F:state G p k s):state K (ren f p) k (ren f s).
Proof.
 destruct F as [M B T O I];constructor;[exact (lift_setup G p K f m M)|intros j e;exact (m _ (B j e))|destruct k as [[]|[]|[]];exact (m _ T)| |].
 - pose proof (m _ O) as h;unfold entry in h;rewrite fact_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in h;exact h.
 - destruct k as [[]|[]|[]];try exact tt;destruct I as [a b];pose proof (m _ a) as ma;pose proof (m _ b) as mb;cbn [motive ArithmeticRankedOccurrenceInduction.test] in ma,mb;rewrite action_rename in ma,mb;split;[exact ma|exact mb|exact ma|exact mb|exact ma|exact mb|exact ma|exact mb].
Defined.
Definition scoped_size G p m u i (C:derives G (scoped p m u)):derives G (Le (nth i [m;u] Zero) (width p)).
Proof. eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 7)) Scope [m;u] i C)|eapply and_right;exact (ArithmeticRankStampShiftSyntax.budgets G (work p))]. Defined.
Definition scope_eq G p m u v (E:derives G (Eq u v)) (C:derives G (scoped p m u)):derives G (scoped p m v).
Proof. eapply ArithmeticFactTransport.transport;[|exact C];split;[apply eq_reflexivity|split;[exact E|exact tt]]. Defined.
Definition leaf G p bit s m u a (F:state G p (Leaf bit) s) (C:derives G (scoped p m u)) (E:derives G (Eq u (unary (ArithmeticNormalConstructors.leaf_tag bit) a))):derives G (out p (Leaf bit) s m u).
Proof.
 pose proof (scope_eq _ _ _ _ _ E C) as sc;assert (ba:derives G (Le a (width p))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact (scoped_size _ _ _ _ 1 sc)]).
 eapply (ArithmeticRankStampShiftInstall.install_at G (work p) (Leaf bit) s m a Zero u (fst(models F)) (locals F) (scoped_size _ _ _ _ 0 C) ba (zero _ _) (scoped_size _ _ _ _ 1 C));[apply symmetry;exact E|exact (witness F)|exact (tests F)|exact sc].
Defined.
Definition nodes G p (binder bit:bool) s j m u x y (F:state G p (shape binder bit) s) (C:derives G (scoped p m u))
 (E:derives G (Eq u (binary (tag (node (shape binder bit))) x y)))
 (X:derives G (moved p j (s 2) x)) (Y:derives G (moved p (next (node (shape binder bit)) j) (s 3) y)):derives G (out p (shape binder bit) s m u).
Proof.
 set (k:=shape binder bit);set (q:=node k);fold k q in F,E,Y|-*.
 pose proof (ArithmeticScopeViews.node_children _ q (p 7) (p 6) m x y (snd (fst (fst (models F)))) (scope_eq G p m _ _ E C)) as sc.
 assert (L:derives G (action p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag k s))) by (unfold k;destruct binder,bit;exact (fst (children F))).
 assert (R:derives G (action p (s 0) (next q (s 1)) (s 3) (s 5) (s 7) (second_flag k s))) by (unfold q,k;destruct binder,bit;exact (snd (children F))).
 pose proof (use G p _ _ _ _ _ _ j m x L X (and_left _ _ _ sc)) as l;pose proof (use G p _ _ _ _ _ _ (next q j) (next q m) y R Y (and_right _ _ _ sc)) as r.
 eapply (ArithmeticRankStampShiftInstall.install_at G (work p) k s m x y u (fst (models F)) (locals F) (scoped_size _ _ _ _ 0 C)
 (scoped_size _ _ _ _ 1 (and_left _ _ _ sc)) (scoped_size _ _ _ _ 1 (and_right _ _ _ sc)) (scoped_size _ _ _ _ 1 C));[unfold k;destruct binder,bit;apply symmetry;exact E|exact (witness F)|exact (tests F)|].
 unfold k,q in *;destruct binder,bit;split;[exact l|exact r|exact l|exact r|exact l|exact r|exact l|exact r].
Defined.
End ArithmeticRankedOffsetRules.
Print Assumptions ArithmeticRankedOffsetRules.nodes.
