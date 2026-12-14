(** A binary substitution has already recursively produced the two new
    stamps. Retain the original root grade when installing the new node. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticFactTransport ArithmeticRawExponentBudget ArithmeticRankStampBudget ArithmeticRankStampConstructors ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionBounds ArithmeticRankedSubstitutionRequest.
Module ArithmeticRankedSubstitutionNodeData.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionBounds.ArithmeticRankedSubstitutionBounds.
Local Abbreviation fs:=(nat->term).
Local Abbreviation one:=(Succ Zero).
Definition shape (binder bit:bool):=if binder then Binder bit else Application bit.
Definition fields (p:fs) (binder:bool) (s:fs) m a b l h r z i:=match i with 0=>p 9|1=>m|2=>a|3=>b|4=>l|5=>r|8=>if binder then h else z|9=>if binder then z else Zero|_=>s i end.
Definition left p k (s:fs) m a l h:=payload p m a (s 6) (first_flag k s) l h.
Definition right p k (s:fs) m b r z:=payload p (next (ArithmeticRankedRedexCases.node k) m) b (s 7) (second_flag k s) r z.
Record parts G p k s m u a b l h r z:=Parts {
 parent:state G p k s;old_cap:derives G (Le (s 0) (p 9));scope:derives G (scoped p m u);
 subject:derives G (Eq u (binary (tag(ArithmeticRankedRedexCases.node k)) a b));
 first:derives G (left p k s m a l h);second:derives G (right p k s m b r z) }.
Arguments parent {G p k s m u a b l h r z} _.
Arguments old_cap {G p k s m u a b l h r z} _.
Arguments scope {G p k s m u a b l h r z} _.
Arguments subject {G p k s m u a b l h r z} _.
Arguments first {G p k s m u a b l h r z} _.
Arguments second {G p k s m u a b l h r z} _.
Definition old_field G p k s i (F:state G p k s) (e:i<arity k):derives G (Le (s i) (p 8)).
Proof. eapply transitive;[exact (locals F i e)|eapply and_left;exact (numeric (setup F))]. Defined.
Definition room G p binder bit s m u a b l h r z (F:parts G p (shape binder bit) s m u a b l h r z):
 forall i,i<arity (shape binder bit)->derives G (Le (fields p binder s m a b l h r z i) (p 4)).
Proof.
 pose (k:=shape binder bit);pose (st:=parent F);pose (R:=setup st);pose proof (base _ _ R) as b0.
 pose proof (and_left _ _ _ (and_right _ _ _ (first F))) as lm;pose proof (and_left _ _ _ (and_right _ _ _ (second F))) as rm.
 assert (L:forall i,derives G (Le (nth i [p 9;m;a;l;s 6;h] Zero) (p 4))) by (intros i;apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ Context [p 9;m;a;l;s 6;h] i lm)).
 assert (V:forall i,derives G (Le (nth i [p 9;next (ArithmeticRankedRedexCases.node k) m;b;r;s 7;z] Zero) (p 4))) by (intros i;apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ Context [p 9;next (ArithmeticRankedRedexCases.node k) m;b;r;s 7;z] i rm)).
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] e.
 - exact (L 0).
 - exact (L 1).
 - exact (L 2).
 - exact (V 2).
 - exact (L 3).
 - exact (V 3).
 - exact (L 4).
 - exact (V 4).
 - destruct binder;[exact (L 5)|exact (V 5)].
 - destruct binder;[exact (V 5)|apply zero].
 - eapply transitive;[exact (old_field G p _ s _ st e)|exact b0].
Defined.
Definition rebuilt (binder bit:bool) (s:nat->term) l r:=if binder then binder_stamp (grade (Binder bit) s) (s 10) l r else app_stamp (s 10) l r.
Definition concrete G p binder bit s m u l r:=let k:=shape binder bit in derives G (payload p m u (grade k s) (flag k) (rebuilt binder bit s l r) (flag k)).
Definition finish_at G p binder bit newbit s m u a b l h r z (F:parts G p (shape binder bit) s m u a b l h r z)
 (same:if binder then bit=newbit else True)
 (tests:derives G (constraints (shape binder newbit) (fields p binder s m a b l h r z)))
 (rows:data G (shape binder newbit) (dst p) (fields p binder s m a b l h r z)):
 concrete G p binder bit s m u l r.
Proof.
 pose (st:=parent F);pose (R:=setup st);pose (k:=shape binder bit);pose (q:=ArithmeticRankedRedexCases.node k);pose (s':=fields p binder s m a b l h r z).
 pose proof (scope_eq G p m u _ (subject F) (scope F)) as cs.
 pose proof (fixed G p k s 4 st) as gr;pose proof (fixed G p k s 5 st) as fl.
 pose proof (and_left _ _ _ (first F)) as lfit;pose proof (and_left _ _ _ (second F)) as rfit.
 assert (db:derives G (Le (s 10) (p 8))) by (eapply (old_field G p k s 10 st);unfold k;destruct binder,bit;cbn;lia).
 destruct binder.
 - cbn in same;subst newbit.
   pose (stamp0:=binder_stamp (grade k s) (s 10) l r).
   pose proof (ArithmeticRankStampBudget.binder G (p 8) (tag q) a b (grade k s) (s 10) l r gr db lfit rfit) as fit0.
   pose proof (ArithmeticRankedSubstitutionBounds.head G p m _ stamp0 _ _ R cs fit0 gr fl) as hc.
   assert (v:derives G (fact (p 5) (p 4) (p 9) m u stamp0 (grade k s) (flag k))).
   { destruct bit.
     all:eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticRankStampConstructors.install G k (dst p) s' (target_model R) (room _ _ _ _ _ _ _ _ _ _ _ _ _ F) hc tests rows)].
     all:split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact (subject F)|repeat split;first [apply eq_reflexivity|exact tt]]]].
   }
   apply and_intro;[|apply and_intro];[eapply ArithmeticRawExponentBudget.result_equal;[apply symmetry;exact (subject F)|apply eq_reflexivity|exact fit0]|exact v|apply own;unfold k;destruct bit;[apply or_right|apply or_left];apply eq_reflexivity].
 - pose (stamp0:=app_stamp (s 10) l r).
   pose proof (ArithmeticRankStampBudget.application G (p 8) a b (s 10) l r db lfit rfit) as fit0.
   pose proof (ArithmeticRankedSubstitutionBounds.head G p m _ stamp0 _ _ R cs fit0 gr fl) as hc.
   assert (v:derives G (fact (p 5) (p 4) (p 9) m u stamp0 (s 10) Zero)).
   { destruct bit,newbit.
     all:match type of tests with derives _ (constraints ?kout _) => eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticRankStampConstructors.install G kout (dst p) s' (target_model R) (room _ _ _ _ _ _ _ _ _ _ _ _ _ F) hc tests rows)] end.
     all:split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact (subject F)|repeat split;first [apply eq_reflexivity|exact tt]]]].
   }
   apply and_intro;[|apply and_intro];[eapply ArithmeticRawExponentBudget.result_equal;[apply symmetry;exact (subject F)|apply eq_reflexivity|exact fit0]|exact v|apply own,or_left,eq_reflexivity].
Defined.
Definition finish G p binder bit newbit s m u a b l h r z (F:parts G p (shape binder bit) s m u a b l h r z)
 (same:if binder then bit=newbit else True)
 (tests:derives G (constraints (shape binder newbit) (fields p binder s m a b l h r z)))
 (rows:data G (shape binder newbit) (dst p) (fields p binder s m a b l h r z)):
 ArithmeticRankedSubstitutionRequest.output G p (shape binder bit) s m u.
Proof. apply (close G p m u _ _ (rebuilt binder bit s l r) (flag (shape binder bit)));exact (finish_at G p binder bit newbit s m u a b l h r z F same tests rows). Defined.
End ArithmeticRankedSubstitutionNodeData.
Print Assumptions ArithmeticRankedSubstitutionNodeData.finish.
