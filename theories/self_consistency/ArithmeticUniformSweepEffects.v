(** Exhaust the effects of the actual pass on a binary source. A returned
    lambda is opened before its component degrees are consumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticUniformSweepWitness ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepCall ArithmeticParallelPassViewSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformSweepEffects.
Import ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepSite.ArithmeticUniformSweepSite.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details.
Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta.
Local Abbreviation contracted:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation payload:=ArithmeticUniformSweepWitness.payload.
Local Abbreviation lam:=(binary TLam).
Definition payload_endpoint G A p d n t l g h u v a b (E:derives G (Eq u v)) (V:derives G (payload A p d n t l g h u a b)):derives G (payload A p d n t l g h v a b).
Proof.
 pose proof (eq_subst G u v (payload A (ren S p) (shift_term d) (shift_term n) (shift_term t) (shift_term l) (shift_term g) (shift_term h) (Var 0) (shift_term a) (shift_term b))) as z;unfold inst in z;rewrite !ArithmeticUniformSweepWitness.payload_sub,!instantiate_shift_term in z.
 rewrite (ArithmeticUniformSweepWitness.payload_ext A _ p _ _ _ _ _ _ _ _ _ (fun i=>instantiate_shift_term u (p i))),(ArithmeticUniformSweepWitness.payload_ext A _ p _ _ _ _ _ _ _ _ _ (fun i=>instantiate_shift_term v (p i))) in z;exact (z E V).
Defined.
Definition details_left G p k n a b u x y v (E:derives G (Eq x v)) (D:derives G (details p k n a b u x y)):derives G (details p k n a b u v y).
Proof.
 pose proof (eq_subst G x v (details (ren S p) k (shift_term n) (shift_term a) (shift_term b) (shift_term u) (Var 0) (shift_term y))) as z;unfold inst in z;rewrite !ArithmeticParallelPassViewSyntax.details_subst,!instantiate_shift_term in z.
 rewrite (ArithmeticParallelPassViewSyntax.details_ext _ p _ _ _ _ _ _ _ (fun i=>instantiate_shift_term x (p i))),(ArithmeticParallelPassViewSyntax.details_ext _ p _ _ _ _ _ _ _ (fun i=>instantiate_shift_term v (p i))) in z;exact (z E D).
Defined.
Definition open_beta G q x y u Z (E:derives G (beta q x y u)) (go:forall K f a b,ext G K f->derives K (Eq (rn f x) (lam a b))->derives K (contracted (ren f q) b (rn f y) (rn f u))->derives K (rename_formula f Z)):derives G Z.
Proof. eapply eliminate;[|exact E];unfold raise;eapply (go _ (fun i=>2+i) (Var 1) (Var 0) (ArithmeticSourceModelWitnesses.under_block 2 G (ArithmeticParallelPassViewSyntax.radius q) _));[eapply and_left;apply here|eapply and_right;apply here]. Defined.
Definition under_site G A p q d k s u C (S:site G A p q d k s u):site (C::G) A p q d k s u.
Proof. destruct S as [M B D T E P O N R];constructor;try (apply under;assumption). destruct k as [[]|[]|[]];first [apply under;exact D|destruct D as [L U];split;apply under;first [exact L|exact U]]. Defined.
Definition beta_case G A p q d old s u x y l r h j (laws:rules A) (S:site G A p q d (Application old) s u)
 (D:derives G (details q AppNode (s 1) (s 2) (s 3) u x y)) (V:derives G (results A p d (Application old) s x y l r h j))
 (B:derives G (beta q x y u)):derives G (answer A p d (Application old) s u).
Proof.
 eapply (open_beta _ q x y u _ B);intros K f a b m E C;rewrite answer_ren.
 pose proof (m _ D) as DD;rewrite ArithmeticParallelPassViewSyntax.details_rename in DD;pose proof (m _ V) as VV;rewrite results_ren in VV.
 eapply (ArithmeticUniformSweepCall.apply_call K A (ren f p) (ren f q) (rn f d) old (ren f s) (rn f u) a b (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) laws (lift _ _ _ _ _ _ _ _ _ _ m S));[eapply details_left;[exact E|exact DD]|apply and_intro;[eapply payload_endpoint;[exact E|eapply and_left;exact VV]|eapply and_right;exact VV]|exact C].
Qed.
Theorem choose G A p q d b v s u x y l r h j (laws:rules A) (S:site G A p q d (shape b v) s u)
 (D:derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y)) (V:derives G (results A p d (shape b v) s x y l r h j)):
 derives G (answer A p d (shape b v) s u).
Proof.
 destruct b.
 - eapply (ArithmeticUniformSweepProvenance.retained G A p q d true v s u x y l r h j laws S D V);[apply eq_reflexivity|destruct v;do 2 eapply and_right;exact D].
 - eapply or_elim;[exact (and_right _ _ _ (and_right _ _ _ D))| |].
   + eapply (ArithmeticUniformSweepProvenance.retained _ A p q d false v s u x y l r h j laws (under_site _ _ _ _ _ _ _ _ _ S));[apply under;exact D|apply under;exact V|eapply and_left;apply here|eapply and_right;apply here].
   + eapply (beta_case _ A p q d v s u x y l r h j laws (under_site _ _ _ _ _ _ _ _ _ S));[apply under;exact D|apply under;exact V|apply here].
Qed.
End ArithmeticUniformSweepEffects.
Print Assumptions ArithmeticUniformSweepEffects.choose.
