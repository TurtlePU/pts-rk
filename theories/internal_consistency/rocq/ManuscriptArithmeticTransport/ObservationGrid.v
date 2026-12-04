(** Collect a bounded two-coordinate observation predicate into the literal
    finite table consumed by the signed-transport theorem. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticPairDeductions
 ArithmeticStructuralCallBounds ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticSuccessorDeductions
 ArithmeticCallSyntax ArithmeticBoundedBlockSubstitution ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptArithmeticTransport Require Import ExactFiniteSet TraceActions BoundedObservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation st:=subst_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block.
Definition map_terms (f:term->term) (p:nat->term) i:=f(p i).
Record predicate:=Predicate {
 test : (nat->term)->term->term->formula;
 test_ren : forall p j t f,rename_formula f(test p j t)=test (map_terms(rn f)p)(rn f j)(rn f t);
 test_sub : forall p j t f,subst_formula f(test p j t)=test (map_terms(st f)p)(st f j)(st f t);
 test_small : forall p j t,bounded(test p j t);
 test_ext : forall p q j t,(forall i,p i=q i)->test p j t=test q j t
}.
Definition matrix Q p V M i j t:=And (Le j M) (And (Le t V) (And (Eq (pair_term j t) i) (test Q p j t))).
Definition entry Q p V M i:=block 2 (Add V M)
 (matrix Q (map_terms(up 2)p) (up 2 V) (up 2 M) (up 2 i) (Var 1) (Var 0)).
Definition shape Q p V M:=entry Q (map_terms sh p) (sh V) (sh M) (Var 0).
Definition length V M:=Succ(pair_term M V).
Definition represents Q p V M F:=ExactFiniteSet.exact_set (shape Q p V M) F (length V M).
Lemma matrix_ren Q p V M i j t f:rename_formula f(matrix Q p V M i j t)=
 matrix Q (map_terms(rn f)p)(rn f V)(rn f M)(rn f i)(rn f j)(rn f t).
Proof. unfold matrix;cbn [rename_formula];rewrite ArithmeticCallSyntax.pair_rename,test_ren;reflexivity. Qed.
Lemma matrix_sub Q p V M i j t f:subst_formula f(matrix Q p V M i j t)=
 matrix Q (map_terms(st f)p)(st f V)(st f M)(st f i)(st f j)(st f t).
Proof. unfold matrix;cbn [subst_formula];rewrite ArithmeticCallSyntax.pair_subst,test_sub;reflexivity. Qed.
Lemma matrix_ext Q p q V M i j t (same:forall k,p k=q k):matrix Q p V M i j t=matrix Q q V M i j t.
Proof. unfold matrix;rewrite (test_ext Q p q _ _ same);reflexivity. Qed.
Lemma entry_ext Q p q V M i (same:forall k,p k=q k):entry Q p V M i=entry Q q V M i.
Proof. unfold entry;f_equal;apply matrix_ext;intro k;unfold map_terms;rewrite same;reflexivity. Qed.
Lemma entry_sub Q p V M i f:subst_formula f(entry Q p V M i)=entry Q (map_terms(st f)p)(st f V)(st f M)(st f i).
Proof. unfold entry;rewrite block_sub,matrix_sub,!ArithmeticGroundHornSyntax.lifted_up;f_equal;
 apply matrix_ext;intro k;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma entry_ren Q p V M i f:rename_formula f(entry Q p V M i)=entry Q (map_terms(rn f)p)(rn f V)(rn f M)(rn f i).
Proof. unfold entry;rewrite ArithmeticBoundedClauseSyntax.block_rename,matrix_ren,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;
 apply matrix_ext;intro k;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma at_index Q p V M i:inst i(shape Q p V M)=entry Q p V M i.
Proof. unfold inst,shape;rewrite entry_sub,!instantiate_shift_term;apply entry_ext;intro k;apply instantiate_shift_term. Qed.
Lemma entry_small Q p V M i:bounded(entry Q p V M i).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold matrix;repeat apply bounded_and;
 first [apply test_small|constructor]. Qed.
Lemma shape_ren Q p V M f:rename_formula (lift_rename f)(shape Q p V M)=shape Q (map_terms(rn f)p)(rn f V)(rn f M).
Proof. unfold shape;rewrite entry_ren,!ArithmeticFormulaActions.rename_shift;apply entry_ext;intro k;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma length_ren V M f:rn f(length V M)=length (rn f V)(rn f M).
Proof. unfold length;cbn [rn];rewrite ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma represents_ren Q p V M F f:rename_formula f(represents Q p V M F)=represents Q (map_terms(rn f)p)(rn f V)(rn f M)(rn f F).
Proof. unfold represents,ExactFiniteSet.exact_set;cbn [rename_formula];rewrite ArithmeticFiniteSetActions.realizes_rename,shape_ren;
 unfold ArithmeticFiniteSetActions.capacity;cbn [rn];rewrite !length_ren;reflexivity. Qed.
Theorem build G Q p V M:derives G (BEx (ArithmeticFiniteSetActions.capacity (length V M))
 (represents Q (map_terms sh p) (sh V) (sh M) (Var 0))).
Proof.
 pose proof (ExactFiniteSet.construct G (shape Q p V M) (length V M) (entry_small _ _ _ _ _)) as E.
 unfold ExactFiniteSet.exists_set,ArithmeticInductionSyntax.insert in E.
 rewrite shape_ren in E. change (sh (length V M)) with (rn S (length V M)) in E;rewrite length_ren in E;exact E.
Qed.
Lemma pack G Q p V M j t (J:derives G(Le j M)) (T:derives G(Le t V)) (P:derives G(test Q p j t)):
 derives G(entry Q p V M (pair_term j t)).
Proof.
 pose (a:=fun i=>nth i [t;j] Zero).
 unfold entry;rewrite <-(tail_formula 2 a (block 2 _ _));apply ArithmeticBoundedBlockSubstitution.introduce.
 - intros [|[|i]] l;try lia;rewrite assign_before,tail_term by lia.
   + eapply transitive;[exact T|apply ArithmeticAdditionCancellation.extend_right].
   + eapply transitive;[exact J|apply ArithmeticDigitBounds.extend_left].
 - rewrite matrix_sub,!assign_up. rewrite (matrix_ext Q _ p) by (intro k;apply assign_up).
   apply and_intro;[exact J|apply and_intro;[exact T|apply and_intro;[apply eq_reflexivity|exact P]]].
Qed.
Lemma write G Q p V M F j t (rep:derives G(represents Q p V M F))
 (J:derives G(Le j M)) (T:derives G(Le t V)) (P:derives G(test Q p j t)):derives G(state F j t).
Proof.
 assert (room:derives G(Le (Succ (pair_term j t)) (length V M))) by
 (apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticStructuralCallBounds.pair_monotone;assumption).
 pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ (and_right _ _ _ rep) room) as h;
 rewrite at_index in h;eapply backward;[exact h|exact (pack _ _ _ _ _ _ _ J T P)].
Qed.
Lemma recover G Q p V M F j t (rep:derives G(represents Q p V M F)) (P:derives G(state F j t)):
 derives G(entry Q p V M (pair_term j t)).
Proof.
 pose proof (ExactFiniteSet.located _ _ _ _ (and_left _ _ _ rep) P) as bound.
 pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ (and_right _ _ _ rep) bound) as E;
 rewrite at_index in E;exact (forward _ _ _ E P).
Qed.
Lemma test_inst Q p j y:inst y (test Q (map_terms sh p) (sh j) (Var 0))=test Q p j y.
Proof. unfold inst;rewrite test_sub,instantiate_shift_term;apply test_ext;intro k;apply instantiate_shift_term. Qed.
Lemma test_inst_first Q p j t:inst j (test Q (map_terms sh p) (Var 0) (sh t))=test Q p j t.
Proof. unfold inst;rewrite test_sub,instantiate_shift_term;apply test_ext;intro k;apply instantiate_shift_term. Qed.
Lemma exchange G Q p i j t u (E:derives G(Eq i j)) (D:derives G(Eq t u)) (P:derives G(test Q p i t)):
 derives G(test Q p j u).
Proof.
 pose proof (eq_subst G i j (test Q (map_terms sh p) (Var 0) (sh t))) as J;rewrite !test_inst_first in J.
 pose proof (eq_subst G t u (test Q (map_terms sh p) (sh j) (Var 0))) as T;rewrite !test_inst in T.
 exact (T D (J E P)).
Qed.
Definition cell Q p V M j t:=And (Le j M)(And (Le t V)(test Q p j t)).
Lemma cell_ren Q p V M j t f:rename_formula f(cell Q p V M j t)=cell Q (map_terms(rn f)p)(rn f V)(rn f M)(rn f j)(rn f t).
Proof. unfold cell;cbn [rename_formula];rewrite test_ren;reflexivity. Qed.
Lemma read G Q p V M F j t (rep:derives G(represents Q p V M F)) (P:derives G(state F j t)):
 derives G(cell Q p V M j t).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact (recover _ _ _ _ _ _ _ _ rep P)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite cell_ren.
 match goal with |- derives (?A::?C) _ => pose proof (here C A) as h end.
 pose proof (and_left _ _ _ h) as limj;pose proof (and_left _ _ _ (and_right _ _ _ h)) as limt.
 pose proof (and_right _ _ _ (and_right _ _ _ h)) as rest.
 pose proof (and_left _ _ _ rest) as E.
 change (up 2 (pair_term j t)) with (rn (fun k=>2+k) (pair_term j t)) in E;rewrite ArithmeticCallSyntax.pair_rename in E.
 pose proof (ArithmeticPairDeductions.first _ _ _ _ _ E) as J;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ E) as T.
 apply and_intro;[eapply left_equality;[exact J|exact limj]|]. apply and_intro;[eapply left_equality;[exact T|exact limt]|].
 eapply exchange;[exact J|exact T|exact (and_right _ _ _ rest)].
Qed.
Print Assumptions build.
Print Assumptions write.
Print Assumptions read.
