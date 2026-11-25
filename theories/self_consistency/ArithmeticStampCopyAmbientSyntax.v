(** An original free index remains visible after replacement. Under j local
    binders its body index is one above its output index; its argument
    index is unchanged at the original argument depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampProgram ArithmeticOffsetShiftProgram ArithmeticStampCopyProgram ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalRows ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyAmbientSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation core:=ArithmeticStampCopyLexicalSyntax.core.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition index (p:fs) j:=Add (p 36) j.
Definition ambient (p:fs):=And (Le (p 36) (p 19)) (And (Le (p 8) (p 0)) (ArithmeticSelectedStampProgram.selected (p 30) (p 29) (p 19) (p 36) (p 17) (p 18) (p 8))).
Definition profile p n t l k j:=And (ambient p) (And (Le k (index p j)) (sourceS p n (Succ(index p j)) t l (p 8))).
Definition input p n t l k j x u a:=And (core p n t l k j x u a) (profile p n t l k j).
Definition out p j u a:=targetS p j (index p j) u a (p 8).
Definition req p n t l k j x u a:=Imp (input p n t l k j x u a) (out p j u a).
Definition action (p:fs) (d n t l g h:term):=alls 5 (width p) (req (ren (fun i=>5+i) p) (up 5 n) (up 5 t) (up 5 l) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma input_ren p n t l k j x u a f:rename_formula f (input p n t l k j x u a)=input (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f j) (rn f x) (rn f u) (rn f a).
Proof. unfold input,profile,ambient,core,shifted,replaced,copied,sourceS;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticStampCopyProgram.copied_rename,!ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma out_ren p j u a f:rename_formula f (out p j u a)=out (ren f p) (rn f j) (rn f u) (rn f a).
Proof. unfold out,targetS;rewrite ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma req_ext p q n t l k j x u a (E:forall i,p i=q i):req p n t l k j x u a=req q n t l k j x u a.
Proof. unfold req,input,out,profile,ambient,core,shifted,replaced,copied,sourceS,targetS,index;repeat rewrite E;reflexivity. Qed.
Lemma req_ren p n t l k j x u a f:rename_formula f (req p n t l k j x u a)=req (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f j) (rn f x) (rn f u) (rn f a).
Proof. unfold req;cbn [rename_formula];rewrite input_ren,out_ren;reflexivity. Qed.
Lemma req_sub p n t l k j x u a f:subst_formula f (req p n t l k j x u a)=req (sub f p) (st f n) (st f t) (st f l) (st f k) (st f j) (st f x) (st f u) (st f a).
Proof. unfold req,input,out,profile,ambient,core,shifted,replaced,copied,sourceS,targetS;cbn [subst_formula];rewrite ArithmeticOffsetShiftProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst,!ArithmeticSelectedStampProgram.selected_subst;reflexivity. Qed.
Lemma action_ext p q d n t l g h (E:forall i,p i=q i):action p d n t l g h=action q d n t l g h.
Proof. unfold action,width;rewrite (E 4),(E 20);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_ren p d n t l g h f:rename_formula f (action p d n t l g h)=action (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold action;rewrite all_block_rename,req_ren,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_sub p d n t l g h f:subst_formula f (action p d n t l g h)=action (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_sub,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold req,input,out,profile,ambient,core,shifted,replaced,copied,sourceS,targetS,ArithmeticOffsetShiftProgram.fact,ArithmeticStampCopyProgram.copied,ArithmeticSelectedStampProgram.selected;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|constructor])) action_ext action_ren action_sub.
Definition use G p d n t l g h k j x u a (A:derives G (action p d n t l g h)) (H:derives G (input p n t l k j x u a)):derives G (out p j u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ z) as z';pose proof (and_left _ _ _ z') as op;pose proof (and_right _ _ _ z') as cp.
 pose (s:=fun q=>nth q [a;u;x;j;k] Zero);assert (bound:forall z,z<5->derives G (Le (s z) (width p))).
 { intros [|[|[|[|[|i]]]]] v;try lia;first [eapply transitive;[first [exact (ArithmeticStampCopyLexicalSyntax.raw_bound _ _ _ _ _ _ op 3)|exact (ArithmeticStampCopyLexicalSyntax.raw_bound _ _ _ _ _ _ op 1)|exact (ArithmeticStampCopyLexicalSyntax.raw_bound _ _ _ _ _ _ op 0)|exact (ArithmeticStampCopyLexicalSyntax.offset_bound _ _ _ _ off 1)]|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[exact (ArithmeticStampCopyLexicalSyntax.copy_bound _ _ _ _ _ _ cp 4)|apply ArithmeticDigitBounds.extend_left]]. }
 pose proof (assigned 5 G _ _ s bound A) as aa;rewrite req_sub,!assign_up,(req_ext _ p _ _ _ _ _ _ _ _ (fun z=>assign_up 5 s (p z))) in aa;exact (imp_elim _ _ _ aa H).
Defined.
Definition introduce G p d n t l g h (go:forall K f,ext G K f->forall k j x u a,derives K (input (ren f p) (rn f n) (rn f t) (rn f l) k j x u a)->derives K (out (ren f p) j u a)):derives G (action p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>5+i) _ (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply here]. Unshelve. apply ArithmeticSourceModelWitnesses.under_block. Defined.
Definition bounds G p n t l k j x u a (H:derives G (input p n t l k j x u a)):derives G (And (Le (index p j) (scalar p)) (Le (p 8) (scalar p))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as A;apply and_intro.
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;eapply and_left;exact A|exact (ArithmeticStampCopyLexicalRows.depth G p j x (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ H))))].
 - eapply transitive;[eapply and_left;eapply and_right;exact A|apply ArithmeticStampCopyLexicalRows.old].
Defined.
End ArithmeticStampCopyAmbientSyntax.
Print Assumptions ArithmeticStampCopyAmbientSyntax.use.
