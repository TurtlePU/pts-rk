(** An index in the interval opened by a de Bruijn offset can carry any
    specified grade. The same underlying decoration is used throughout. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticSourceModelWitnesses.
Module ArithmeticSelectedGapSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition offset (p:fs) k t u:=ArithmeticOffsetShiftProgram.fact (p 6) (Succ (p 4)) k (p 7) t u.
Definition input (p:fs) k i t u:=And (Le k i) (And (Le (Succ i) (Add k (p 7))) (offset p k t u)).
Definition out (p:fs) n i u l:=ArithmeticSelectedStampProgram.selected (p 10) (p 9) (Add n (p 7)) i u l (p 8).
Definition req p n t l k i u:=Imp (input p k i t u) (out p n i u l).
Definition width (p:fs):=Add (p 4) (p 4).
Definition action (p:fs) (d n t l g h:term):=alls 3 (width p) (req (ren (fun i=>3+i) p) (up 3 n) (up 3 t) (up 3 l) (Var 2) (Var 1) (Var 0)).
Lemma input_rename p k i t u f:rename_formula f (input p k i t u)=input (ren f p) (rn f k) (rn f i) (rn f t) (rn f u).
Proof. unfold input,offset;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma out_rename p n i u l f:rename_formula f (out p n i u l)=out (ren f p) (rn f n) (rn f i) (rn f u) (rn f l).
Proof. unfold out;rewrite ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma req_ext p q n t l k i u (E:forall a,p a=q a):req p n t l k i u=req q n t l k i u.
Proof. unfold req,input,offset,out;repeat rewrite E;reflexivity. Qed.
Lemma req_rename p n t l k i u f:rename_formula f (req p n t l k i u)=req (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f i) (rn f u).
Proof. unfold req;cbn [rename_formula];rewrite input_rename,out_rename;reflexivity. Qed.
Lemma req_subst p n t l k i u f:subst_formula f (req p n t l k i u)=req (sub f p) (st f n) (st f t) (st f l) (st f k) (st f i) (st f u).
Proof. unfold req,input,offset,out;cbn [subst_formula];rewrite ArithmeticOffsetShiftProgram.fact_subst,ArithmeticSelectedStampProgram.selected_subst;reflexivity. Qed.
Lemma action_ext p q d n t l g h (E:forall i,p i=q i):action p d n t l g h=action q d n t l g h.
Proof. unfold action,width;rewrite (E 4);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_rename p d n t l g h f:rename_formula f (action p d n t l g h)=action (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold action;rewrite all_block_rename,req_rename,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_subst p d n t l g h f:subst_formula f (action p d n t l g h)=action (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_subst,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold req,input,out,offset,ArithmeticOffsetShiftProgram.fact,ArithmeticSelectedStampProgram.selected;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|constructor])) action_ext action_rename action_subst.
Definition field G p k i t u (H:derives G (input p k i t u)) a:derives G (Le (nth a [k;p 7;t;u] Zero) (p 4)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Shift [k;p 7;t;u] a (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition index_bound G p k i t u (H:derives G (input p k i t u)):derives G (Le i (width p)).
Proof. apply ArithmeticCallBounds.forget_successor;eapply transitive;[eapply and_left;eapply and_right;exact H|apply ArithmeticAdditionOrder.monotone;[exact (field G p k i t u H 0)|exact (field G p k i t u H 1)]]. Defined.
Definition use G p d n t l g h k i u (A:derives G (action p d n t l g h)) (H:derives G (input p k i t u)):derives G (out p n i u l).
Proof.
 pose (s:=fun j=>nth j [u;i;k] Zero);assert (b:forall j,j<3->derives G (Le (s j) (width p))).
 { intros [|[|[|j]]] e;try lia;first [exact (index_bound G p k i t u H)|eapply transitive;[first [exact (field G p k i t u H 3)|exact (field G p k i t u H 0)]|apply ArithmeticAdditionCancellation.extend_right]]. }
 pose proof (assigned 3 G _ _ s b A) as aa;rewrite req_subst,!assign_up,(req_ext _ p _ _ _ _ _ _ (fun j=>assign_up 3 s (p j))) in aa;exact (imp_elim _ _ _ aa H).
Defined.
Definition introduce G p d n t l g h (go:forall K f,ext G K f->forall k i u,derives K (input (ren f p) k i (rn f t) u)->derives K (out (ren f p) (rn f n) i u (rn f l))):derives G (action p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>3+i) _ (Var 2) (Var 1) (Var 0));[apply here]. Unshelve. apply ArithmeticSourceModelWitnesses.under_block. Defined.
End ArithmeticSelectedGapSyntax.
Print Assumptions ArithmeticSelectedGapSyntax.use.
