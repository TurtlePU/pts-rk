(** Transport a free selected index at or above an arbitrary cutoff.
    The offset changes its index by precisely the inserted length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticSelectedGapSyntax ArithmeticSelectedShiftRows ArithmeticSourceModelWitnesses.
Module ArithmeticSelectedUpperSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation selected:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation offset:=ArithmeticSelectedGapSyntax.offset.
Local Abbreviation out:=ArithmeticSelectedGapSyntax.out.
Definition before (p:fs) n i t l:=ArithmeticSelectedStampProgram.selected (p 12) (p 11) n i t l (p 8).
Definition input (p:fs) n t l k i u:=And (Le k i) (And (Le i n) (And (before p n i t l) (offset p k t u))).
Definition req p n t l k i u:=Imp (input p n t l k i u) (out p n (Add i (p 7)) u l).
Definition width (p:fs):=Add (p 11) (p 4).
Definition action (p:fs) (d n t l g h:term):=alls 3 (width p) (req (ren (fun i=>3+i) p) (up 3 n) (up 3 t) (up 3 l) (Var 2) (Var 1) (Var 0)).
Lemma input_rename p n t l k i u f:rename_formula f (input p n t l k i u)=input (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f i) (rn f u).
Proof. unfold input,before,offset;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename,ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma req_ext p q n t l k i u (E:forall a,p a=q a):req p n t l k i u=req q n t l k i u.
Proof. unfold req,input,offset,out,before;repeat rewrite E;reflexivity. Qed.
Lemma req_rename p n t l k i u f:rename_formula f (req p n t l k i u)=req (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f i) (rn f u).
Proof. unfold req;cbn [rename_formula];rewrite input_rename,ArithmeticSelectedGapSyntax.out_rename;reflexivity. Qed.
Lemma req_subst p n t l k i u f:subst_formula f (req p n t l k i u)=req (sub f p) (st f n) (st f t) (st f l) (st f k) (st f i) (st f u).
Proof. unfold req,input,offset,out,before;cbn [subst_formula];rewrite ArithmeticOffsetShiftProgram.fact_subst,!ArithmeticSelectedStampProgram.selected_subst;reflexivity. Qed.
Lemma action_ext p q d n t l g h (E:forall i,p i=q i):action p d n t l g h=action q d n t l g h.
Proof. unfold action,width;rewrite (E 4),(E 11);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_rename p d n t l g h f:rename_formula f (action p d n t l g h)=action (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold action;rewrite all_block_rename,req_rename,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_subst p d n t l g h f:subst_formula f (action p d n t l g h)=action (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_subst,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold req,input,out,before,offset,ArithmeticOffsetShiftProgram.fact,ArithmeticSelectedStampProgram.selected;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|constructor])) action_ext action_rename action_subst.
Definition use G p d n t l g h k i u (A:derives G (action p d n t l g h)) (H:derives G (input p n t l k i u)):derives G (out p n (Add i (p 7)) u l).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as O;pose (bnd:=ArithmeticSelectedShiftRows.arity_field _ _ _ _ _ O).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as V.
 assert (ib:derives G (Le i (p 11))) by (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 11)) Context [n;i;t;l;p 8] 1 V)).
 pose (s:=fun j=>nth j [u;i;k] Zero);assert (b:forall j,j<3->derives G (Le (s j) (width p))) by (intros [|[|[|j]]] e;try lia;first [eapply transitive;[exact ib|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[first [exact (bnd 0)|exact (bnd 3)]|apply ArithmeticDigitBounds.extend_left]]).
 pose proof (assigned 3 G _ _ s b A) as aa;rewrite req_subst,!assign_up,(req_ext _ p _ _ _ _ _ _ (fun j=>assign_up 3 s (p j))) in aa;exact (imp_elim _ _ _ aa H).
Defined.
Definition introduce G p d n t l g h (go:forall K f,ext G K f->forall k i u,derives K (input (ren f p) (rn f n) (rn f t) (rn f l) k i u)->derives K (out (ren f p) (rn f n) (Add i (rn f (p 7))) u (rn f l))):derives G (action p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>3+i) _ (Var 2) (Var 1) (Var 0));[apply here]. Unshelve. apply ArithmeticSourceModelWitnesses.under_block. Defined.
End ArithmeticSelectedUpperSyntax.
Print Assumptions ArithmeticSelectedUpperSyntax.use.
