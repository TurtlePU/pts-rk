(** Each branch proves the shifted Tree or Children at its original witness.
    The induction hypotheses only concern strict subproofs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticPairDeductions ArithmeticBoundedQuantifierBlocks ArithmeticShiftNodeView ArithmeticOperationLeaves
 ArithmeticCallSyntax ArithmeticArgumentPruning.
From PTSrk.FiniteObservations Require Import ObservationProgram.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftNodes ShiftBranches PullResources PullNodes ForwardBudget ForwardInduction ForwardFrames.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Ltac shifted mv h:=let z:=fresh in pose proof (mv _ h) as z;
 unfold old,new,rawf in z;rewrite ?funded_ren,?prior_ren,?aligned_ren,?fact_rename in z;
 cbn [map rename_term rename_formula] in z;
 repeat first [rewrite ArithmeticCallSyntax.pair_rename in z|rewrite ArithmeticArgumentPruning.unary_rename in z|rewrite binary_rename in z];
 exact z.
Definition node G P kind k s t y goal (M:derives G (funded P)) (S0:derives G (rawf P Shift [k;binary (tag kind) s t;y]))
 (go:forall J f x u,extension G J f->derives J (Eq (rn f y) (binary (tag kind) x u))->
 derives J (rawf (map_terms (rn f) P) Shift [rn f k;rn f s;x])->
 derives J (rawf (map_terms (rn f) P) Shift [next kind (rn f k);rn f t;u])->derives J (rename_formula f goal)):derives G goal.
Proof.
 pose proof (ArithmeticShiftNodeView.node_view G kind _ _ _ _ _ _ ltac:(fund_part M) S0) as V.
 unfold ArithmeticShiftNodeView.result in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 eapply (go _ _ (Var 1) (Var 0));[apply enter|eapply and_left,here|eapply and_left,and_right,here|eapply and_right,and_right,here].
Defined.

Definition sort_case G P j k a E F y (M:derives G (funded P))
 (O:derives G (old P Tree [a;E;unary TSort a;atom NZero;atom CSort]))
 (S0:derives G (rawf P Shift [k;unary TSort a;y])) (A:derives G (aligned P j k a E F (atom NZero) (atom CSort))):
 derives G (new P Tree [a;F;y;atom NZero;atom CSort]).
Proof.
 pose (eq:=ArithmeticOperationLeaves.shift_sort_value G _ _ _ _ _ _ ltac:(fund_part M) S0).
 apply (new_subject _ _ _ _ _ _ _ _ _ (symmetry _ _ _ eq)),sort_observed with (R:=raw_table P)(m:=Succ(raw_bound P));[fund_part M|].
 exact (head_price G P true _ _ _ _ _ _ _ _ _ M (raw_output _ _ _ _ _ _ eq S0) A).
Defined.

Definition variable_case G P j k a E F c i q y (M:derives G (funded P))
 (O:derives G (old P Tree [a;E;unary TVar c;q;atom CVar]))
 (S0:derives G (rawf P Shift [k;unary TVar c;y])) (A:derives G (aligned P j k a E F q (atom CVar)))
 (N:derives G (rawf P Natural [c;i])) (L:derives G (old P Lookup [E;i;q])):
 derives G (new P Tree [a;F;y;q;atom CVar]).
Proof.
 pose (policy0:=read _ _ _ _ _ _ _ (and_left _ _ _ A) L).
 eapply shift_view;[fund_part M|exact N|exact S0|].
 intros J f c' index mv Y num bump;unfold new;rewrite fact_rename;cbn [map rename_term].
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (funded P')) by (shifted mv M).
 assert (s:derives J (rawf P' Shift [rn f k;unary TVar (rn f c);rn f y])) by (shifted mv S0).
 assert (a0:derives J (aligned P' (rn f j) (rn f k) (rn f a) (rn f E) (rn f F) (rn f q) (atom CVar))) by (shifted mv A).
 assert (o:derives J (old P' Tree [rn f a;rn f E;unary TVar (rn f c);rn f q;atom CVar])) by (shifted mv O).
 pose proof (mv _ policy0) as pol;rewrite line_ren in pol.
 apply (new_subject J P' _ _ _ _ _ _ _ (symmetry _ _ _ Y)).
 eapply (write_variable _ _ (raw_table P') (Succ(raw_bound P')) _ _ _ c' index);[fund_part m|exact num| |].
 - eapply bumped_lookup;[exact pol|exact bump|]. eapply lookup_price;[exact m|exact num|exact a0].
 - exact (head_price J P' true _ _ _ _ _ _ _ _ _ m (raw_output _ _ _ _ _ _ Y s) a0).
Defined.
Definition lambda_case G P j k a E F s b y xs q d (M:derives G (funded P))
 (I:derives G (prior P (unary CAbstraction d)))
 (O:derives G (old P Tree [a;E;binary TLam s b;pair_term xs q;unary CAbstraction d]))
 (S0:derives G (rawf P Shift [k;binary TLam s b;y])) (A:derives G (aligned P j k a E F (pair_term xs q) (unary CAbstraction d)))
 (B:derives G (old P Tree [a;cell E xs;b;q;d])):
 derives G (new P Tree [a;F;y;pair_term xs q;unary CAbstraction d]).
Proof.
 pose (A':=ForwardFrames.lambda _ _ _ _ _ _ _ _ _ _ M A).
 eapply (node G P LamNode);[exact M|exact S0|].
 intros J f x u mv Y sa sb;unfold new;rewrite fact_rename;cbn [map];rewrite ArithmeticCallSyntax.pair_rename,ArithmeticArgumentPruning.unary_rename.
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (funded P')) by (shifted mv M).
 assert (s0:derives J (rawf P' Shift [rn f k;binary TLam (rn f s) (rn f b);rn f y])) by (shifted mv S0).
 apply (new_subject J P' _ _ _ _ _ _ _ (symmetry _ _ _ Y)),PullNodes.write_lam;[fund_part m| |].
 - eapply (head_price _ _ true);[exact m|exact (raw_output _ _ _ _ _ _ Y s0)|shifted mv A].
 - eapply (child J P' true (unary CAbstraction (rn f d)));[exact m|shifted mv I|apply ArithmeticPairDeductions.right_bound|
    shifted mv B|exact sb|shifted mv A'].
Defined.
Definition app_case G P j k a E F s t y q xs d ds (M:derives G (funded P))
 (I:derives G (prior P (pair_term xs (pair_term d ds))))
 (O:derives G (old P Tree [a;E;binary TApp s t;q;pair_term xs (pair_term d ds)]))
 (S0:derives G (rawf P Shift [k;binary TApp s t;y])) (A:derives G (aligned P j k a E F q (pair_term xs (pair_term d ds))))
 (X:derives G (old P Context [xs])) (Fn:derives G (old P Tree [a;E;s;pair_term xs q;d]))
 (U:derives G (old P Children [a;E;t;xs;ds])):
 derives G (new P Tree [a;F;y;q;pair_term xs (pair_term d ds)]).
Proof.
 eapply (node G P AppNode);[exact M|exact S0|].
 intros J f g u mv Y sa sb;unfold new;rewrite fact_rename;cbn [map];rewrite !ArithmeticCallSyntax.pair_rename.
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (funded P')) by (shifted mv M).
 assert (s0:derives J (rawf P' Shift [rn f k;binary TApp (rn f s) (rn f t);rn f y])) by (shifted mv S0).
 pose (proof:=pair_term (rn f xs) (pair_term (rn f d) (rn f ds))).
 assert (ih:derives J (prior P' proof)) by (shifted mv I).
 apply (new_subject J P' _ _ _ _ _ _ _ (symmetry _ _ _ Y)),PullNodes.write_app;[fund_part m| | | |].
 - eapply (head_price _ _ true);[exact m|exact (raw_output _ _ _ _ _ _ Y s0)|shifted mv A].
 - apply PullResources.copy;[fund_part m|shifted mv X].
 - eapply (child J P' true proof);[exact m|exact ih| |shifted mv Fn|exact sa|let h:=constr:(ForwardFrames.function _ _ _ _ _ _ _ _ _ _ _ A) in shifted mv h].
   eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 - eapply (child J P' false proof);[exact m|exact ih| |shifted mv U|exact sb|let h:=constr:(ForwardFrames.argument _ _ _ _ _ _ _ _ _ _ _ A) in shifted mv h].
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition nil_case G P j k a E F t y (M:derives G (funded P))
 (O:derives G (old P Children [a;E;t;atom GEmpty;atom GEmpty]))
 (S0:derives G (rawf P Shift [k;t;y])) (A:derives G (aligned P j k a E F (atom GEmpty) (atom GEmpty))):
 derives G (new P Children [a;F;y;atom GEmpty;atom GEmpty]).
Proof. apply PullNodes.write_nil;[fund_part M|exact (head_price _ _ false _ _ _ _ _ _ _ _ _ M S0 A)]. Defined.
Definition cons_case G P j k a E F t y q xs d ds (M:derives G (funded P)) (I:derives G (prior P (pair_term d ds)))
 (O:derives G (old P Children [a;E;t;pair_term q xs;pair_term d ds])) (S0:derives G (rawf P Shift [k;t;y]))
 (A:derives G (aligned P j k a E F (pair_term q xs) (pair_term d ds))) (Hd:derives G (old P Tree [a;E;t;q;d])) (Tl:derives G (old P Children [a;E;t;xs;ds])):
 derives G (new P Children [a;F;y;pair_term q xs;pair_term d ds]).
Proof.
 apply PullNodes.write_cons;[fund_part M|exact (head_price _ _ false _ _ _ _ _ _ _ _ _ M S0 A)| |].
 - eapply (child _ _ true);[exact M|exact I|apply ArithmeticPairDeductions.left_bound|exact Hd|exact S0|
   exact (list_child _ _ _ _ _ _ _ _ _ _ _ true A)].
 - eapply (child _ _ false);[exact M|exact I|apply ArithmeticPairDeductions.right_bound|exact Tl|exact S0|
   exact (list_child _ _ _ _ _ _ _ _ _ _ _ false A)].
Defined.
Print Assumptions lambda_case.
Print Assumptions app_case.
Print Assumptions cons_case.
