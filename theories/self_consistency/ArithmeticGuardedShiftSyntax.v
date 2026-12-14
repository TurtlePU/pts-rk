(** A shift preserves every binder selection in the original rank decoration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticSelectedGapSyntax ArithmeticSelectedShiftRows ArithmeticGuardedStampProgram ArithmeticSourceModelWitnesses.
Module ArithmeticGuardedShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation offset:=ArithmeticSelectedGapSyntax.offset.
Definition before (p:fs) n t l:=ArithmeticGuardedStampProgram.guarded (p 15) (p 11) n t l.
Definition out (p:fs) n u l:=ArithmeticGuardedStampProgram.guarded (p 16) (p 9) (Add n (p 7)) u l.
Definition input (p:fs) n t l k u:=And (before p n t l) (offset p k t u).
Definition req p n t l k u:=Imp (input p n t l k u) (out p n u l).
Definition width (p:fs):=p 4.
Definition action (p:fs) (d n t l g h:term):=alls 2 (width p) (req (ren (fun i=>2+i) p) (up 2 n) (up 2 t) (up 2 l) (Var 1) (Var 0)).
Lemma input_rename p n t l k u f:rename_formula f (input p n t l k u)=input (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f u).
Proof. unfold input,before,offset;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename,ArithmeticGuardedStampProgram.guarded_rename;reflexivity. Qed.
Lemma out_rename p n u l f:rename_formula f (out p n u l)=out (ren f p) (rn f n) (rn f u) (rn f l).
Proof. unfold out;rewrite ArithmeticGuardedStampProgram.guarded_rename;reflexivity. Qed.
Lemma req_ext p q n t l k u (E:forall a,p a=q a):req p n t l k u=req q n t l k u.
Proof. unfold req,input,offset,out,before;repeat rewrite E;reflexivity. Qed.
Lemma req_rename p n t l k u f:rename_formula f (req p n t l k u)=req (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f u).
Proof. unfold req;cbn [rename_formula];rewrite input_rename,out_rename;reflexivity. Qed.
Lemma req_subst p n t l k u f:subst_formula f (req p n t l k u)=req (sub f p) (st f n) (st f t) (st f l) (st f k) (st f u).
Proof. unfold req,input,out,before,offset;cbn [subst_formula];rewrite ArithmeticOffsetShiftProgram.fact_subst,!ArithmeticGuardedStampProgram.guarded_subst;reflexivity. Qed.
Lemma action_ext p q d n t l g h (E:forall i,p i=q i):action p d n t l g h=action q d n t l g h.
Proof. unfold action,width;rewrite (E 4);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_rename p d n t l g h f:rename_formula f (action p d n t l g h)=action (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold action;rewrite all_block_rename,req_rename,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_subst p d n t l g h f:subst_formula f (action p d n t l g h)=action (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_subst,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold req,input,out,before,offset,ArithmeticOffsetShiftProgram.fact,ArithmeticGuardedStampProgram.guarded;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|constructor])) action_ext action_rename action_subst.
Definition use G p d n t l g h k u (A:derives G (action p d n t l g h)) (H:derives G (input p n t l k u)):derives G (out p n u l).
Proof.
 pose proof (and_right _ _ _ H) as O;pose (bnd:=ArithmeticSelectedShiftRows.arity_field _ _ _ _ _ O).
 pose (s:=fun j=>nth j [u;k] Zero);assert (b:forall j,j<2->derives G (Le (s j) (width p))) by (intros [|[|j]] e;try lia;first [exact (bnd 3)|exact (bnd 0)]).
 pose proof (assigned 2 G _ _ s b A) as aa;rewrite req_subst,!assign_up,(req_ext _ p _ _ _ _ _ (fun j=>assign_up 2 s (p j))) in aa;exact (imp_elim _ _ _ aa H).
Defined.
Definition introduce G p d n t l g h (go:forall K f,ext G K f->forall k u,derives K (input (ren f p) (rn f n) (rn f t) (rn f l) k u)->derives K (out (ren f p) (rn f n) u (rn f l))):derives G (action p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>2+i) _ (Var 1) (Var 0));[apply here]. Unshelve. apply ArithmeticSourceModelWitnesses.under_block. Defined.
End ArithmeticGuardedShiftSyntax.
Print Assumptions ArithmeticGuardedShiftSyntax.use.
