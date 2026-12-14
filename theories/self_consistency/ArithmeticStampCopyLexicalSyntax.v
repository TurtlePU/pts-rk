(** The lexical invariant for an actual raw substitution and the particular
    output stamp in its decoration-copy graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticSelectedGapSyntax ArithmeticSelectedShiftRows ArithmeticGuardedStampProgram ArithmeticStampCopyProgram ArithmeticStampCopyLexicalStorage ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyLexicalSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition core (p:fs) n t l k j x u a:=And (Le j n) (And (shifted p j x) (And (replaced p k x t u) (copied p k t l a))).
Definition profile (guarded:bool) (p:fs) n t l k j i:=if guarded then sourceG p n t l else And (Le (Succ i) k) (And (Le (Succ i) j) (And (Le (p 8) (p 0)) (sourceS p n i t l (p 8)))).
Definition input guarded p n t l k j i x u a:=And (core p n t l k j x u a) (profile guarded p n t l k j i).
Definition out (guarded:bool) (p:fs) j i u a:=if guarded then targetG p j u a else targetS p j i u a (p 8).
Definition req guarded p n t l k j i x u a:=Imp (input guarded p n t l k j i x u a) (out guarded p j i u a).
Definition action guarded (p:fs) (d n t l g h:term):=alls 6 (width p) (req guarded (ren (fun i=>6+i) p) (up 6 n) (up 6 t) (up 6 l) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma input_rename b p n t l k j i x u a f:rename_formula f (input b p n t l k j i x u a)=input b (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f j) (rn f i) (rn f x) (rn f u) (rn f a).
Proof. destruct b;unfold input,core,profile,shifted,replaced,copied,sourceG,sourceS;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticStampCopyProgram.copied_rename;first [rewrite ArithmeticSelectedStampProgram.selected_rename|rewrite ArithmeticGuardedStampProgram.guarded_rename];reflexivity. Qed.
Lemma out_rename b p j i u a f:rename_formula f (out b p j i u a)=out b (ren f p) (rn f j) (rn f i) (rn f u) (rn f a).
Proof. destruct b;unfold out,targetG,targetS;first [rewrite ArithmeticGuardedStampProgram.guarded_rename|rewrite ArithmeticSelectedStampProgram.selected_rename];reflexivity. Qed.
Lemma req_ext b p q n t l k j i x u a (E:forall y,p y=q y):req b p n t l k j i x u a=req b q n t l k j i x u a.
Proof. destruct b;unfold req,input,core,profile,shifted,replaced,copied,out,sourceS,sourceG,targetS,targetG;repeat rewrite E;reflexivity. Qed.
Lemma req_rename b p n t l k j i x u a f:rename_formula f (req b p n t l k j i x u a)=req b (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f j) (rn f i) (rn f x) (rn f u) (rn f a).
Proof. unfold req;cbn [rename_formula];rewrite input_rename,out_rename;reflexivity. Qed.
Lemma req_subst b p n t l k j i x u a f:subst_formula f (req b p n t l k j i x u a)=req b (sub f p) (st f n) (st f t) (st f l) (st f k) (st f j) (st f i) (st f x) (st f u) (st f a).
Proof. destruct b;unfold req,input,core,profile,shifted,replaced,copied,out,sourceS,sourceG,targetS,targetG;cbn [subst_formula];rewrite ArithmeticOffsetShiftProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst;first [rewrite !ArithmeticSelectedStampProgram.selected_subst|rewrite !ArithmeticGuardedStampProgram.guarded_subst];reflexivity. Qed.
Lemma action_ext b p q d n t l g h (E:forall i,p i=q i):action b p d n t l g h=action b q d n t l g h.
Proof. unfold action,width;rewrite (E 4),(E 20);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_rename b p d n t l g h f:rename_formula f (action b p d n t l g h)=action b (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold action;rewrite all_block_rename,req_rename,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_subst b p d n t l g h f:subst_formula f (action b p d n t l g h)=action b (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_subst,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive b:=ArithmeticRankedOccurrenceInduction.Motive (action b)
 (fun p d n t l g h=>ltac:(destruct b;apply alls_bounded;unfold req,input,core,profile,out,shifted,replaced,copied,sourceG,targetG,sourceS,targetS,ArithmeticOffsetShiftProgram.fact,ArithmeticStampCopyProgram.copied,ArithmeticGuardedStampProgram.guarded,ArithmeticSelectedStampProgram.selected;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|constructor])) (action_ext b) (action_rename b) (action_subst b).
Definition raw_bound G p k x t u (O:derives G (replaced p k x t u)) z:derives G (Le (nth z [k;x;t;u] Zero) (p 4)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Substitute [k;x;t;u] z O). Defined.
Definition offset_bound G p j x (O:derives G (shifted p j x)) z:derives G (Le (nth z [Zero;j;p 17;x] Zero) (p 4)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Shift [Zero;j;p 17;x] z O). Defined.
Definition copy_bound G p k t l a (C:derives G (copied p k t l a)) z:derives G (Le (nth z [p 18;k;t;l;a] Zero) (p 20)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 20)) Context [p 18;k;t;l;a] z C). Defined.
Definition use G b p d n t l g h k j i x u a (I:derives G (Le i (width p))) (A:derives G (action b p d n t l g h)) (H:derives G (input b p n t l k j i x u a)):derives G (out b p j i u a).
Proof.
 pose proof (and_left _ _ _ H) as core0;pose proof (and_right _ _ _ core0) as S0;pose proof (and_left _ _ _ S0) as off;pose proof (and_right _ _ _ S0) as B;pose proof (and_left _ _ _ B) as op;pose proof (and_right _ _ _ B) as cp.
 pose (s:=fun z=>nth z [a;u;x;i;j;k] Zero);assert (bound:forall z,z<6->derives G (Le (s z) (width p))).
 { intros [|[|[|[|[|[|[|z]]]]]]] e;try lia;first [exact I|eapply transitive;[first [exact (raw_bound _ _ _ _ _ _ op 3)|exact (raw_bound _ _ _ _ _ _ op 1)|exact (raw_bound _ _ _ _ _ _ op 0)|exact (offset_bound _ _ _ _ off 1)]|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[exact (copy_bound _ _ _ _ _ _ cp 4)|apply ArithmeticDigitBounds.extend_left]]. }
 pose proof (assigned 6 G _ _ s bound A) as aa;rewrite req_subst,!assign_up,(req_ext _ _ p _ _ _ _ _ _ _ _ _ (fun z=>assign_up 6 s (p z))) in aa;exact (imp_elim _ _ _ aa H).
Defined.
Definition introduce G b p d n t l g h (go:forall K f,ext G K f->forall k j i x u a,derives K (input b (ren f p) (rn f n) (rn f t) (rn f l) k j i x u a)->derives K (out b (ren f p) j i u a)):derives G (action b p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>6+i) _ (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply here]. Unshelve. apply ArithmeticSourceModelWitnesses.under_block. Defined.
End ArithmeticStampCopyLexicalSyntax.
Print Assumptions ArithmeticStampCopyLexicalSyntax.use.
