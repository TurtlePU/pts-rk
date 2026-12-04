(** Pull the six canonical observation clauses back through an original Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticIndexBump ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticPairDeductions ArithmeticBoundedQuantifierBlocks ArithmeticShiftNodeView ArithmeticOperationLeaves
 ArithmeticCallSyntax ArithmeticArgumentPruning.
From PTSrk.FiniteObservations Require Import ObservationProgram.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftBranches PullResources PullNodes PullLookup PullInduction ShiftPreimage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Ltac shifted mv h:=let z:=fresh in pose proof (mv _ h) as z;
 unfold old,new,rawf in z;rewrite ?ready_ren,?prior_ren,?aligned_ren,?fact_rename in z;
 cbn [map rename_term rename_formula] in z;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?binary_rename in z;exact z.
Definition raw_input G P k t y z (E:derives G (Eq y z)) (H:derives G (rawf P Shift [k;y;t])):
 derives G (rawf P Shift [k;z;t]).
Proof. eapply (ArithmeticFactTransport.transport _ _ _ _ [k;y;t]);[|exact H];repeat split;first [exact E|apply eq_reflexivity|exact tt]. Defined.

Definition sort_case G P k a E F y (M:derives G (ready P))
 (O:derives G (old P Tree [a;E;unary TSort a;atom NZero;atom CSort]))
 (S0:derives G (rawf P Shift [k;y;unary TSort a])) (A:derives G (aligned P k E F)):
 derives G (new P Tree [a;F;y;atom NZero;atom CSort]).
Proof.
 pose (eq:=ShiftPreimage.sort G _ _ _ _ _ ltac:(component M) S0).
 apply (new_subject _ _ _ _ _ _ _ _ _ (symmetry _ _ _ eq)),sort_observed with (R:=raw_table P)(m:=Succ(raw_bound P));[component M|].
 exact (head_price G P true _ _ _ _ _ _ _ _ M O (raw_input _ _ _ _ _ _ eq S0) A).
Defined.

Lemma use_bump G P k E F i j q (A:derives G (policy P k E F))
 (B:derives G (ArithmeticIndexBump.bump k i j)) (L:derives G (old P Lookup [E;j;q]))
 (pay:derives G (Le (invoke Lookup [F;i;q]) (new_bound P))):derives G (new P Lookup [F;i;q]).
Proof.
 eapply or_elim;[exact B| |].
 all:match goal with |-derives (?h::?ctx) _=>pose proof (and_right _ _ _ (here ctx h)) as eq;
   lazymatch type of eq with derives _ (Eq _ ?v)=>
     assert (look:derives (h::ctx) (old P Lookup [E;v;q])) by
       (eapply (ArithmeticFactTransport.transport _ _ _ _ [E;j;q]);[repeat split;first [exact eq|apply eq_reflexivity|exact tt]|apply under;exact L]) end end.
 all:assert (bound:derives _ (Le i (old_bound P))) by
   (first [exact (old_field _ _ _ _ 1 look)|eapply ArithmeticCallBounds.forget_successor;exact (old_field _ _ _ _ 1 look)]).
 all:pose proof (PullLookup.read _ _ _ _ _ _ _ (under _ _ _ A) bound (old_field _ _ _ _ 2 look)) as both.
 - exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (and_left _ _ _ both) (and_left _ _ _ (here _ _))) look) (under _ _ _ pay)).
 - exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (and_right _ _ _ both) (and_left _ _ _ (here _ _))) look) (under _ _ _ pay)).
Qed.
Definition variable_case G P k a E F c i q y (M:derives G (ready P))
 (O:derives G (old P Tree [a;E;unary TVar c;q;atom CVar]))
 (S0:derives G (rawf P Shift [k;y;unary TVar c])) (A:derives G (aligned P k E F))
 (N:derives G (rawf P Natural [c;i])) (L:derives G (old P Lookup [E;i;q])):
 derives G (new P Tree [a;F;y;q;atom CVar]).
Proof.
 eapply ShiftPreimage.variable;[component M|exact S0|exact N|].
 intros J f c' j mv Y num bump;unfold new;rewrite fact_rename;cbn [map rename_term].
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (ready P')) by (shifted mv M).
 assert (s:derives J (rawf P' Shift [rn f k;rn f y;unary TVar (rn f c)])) by (shifted mv S0).
 assert (a0:derives J (aligned P' (rn f k) (rn f E) (rn f F))) by (shifted mv A).
 assert (o:derives J (old P' Tree [rn f a;rn f E;unary TVar (rn f c);rn f q;atom CVar])) by (shifted mv O).

 apply (new_subject J P' _ _ _ _ _ _ _ (symmetry _ _ _ Y)).
 eapply (write_variable _ _ (raw_table P') (Succ(raw_bound P')) _ _ _ c' j);[component m|exact num| |].
 - assert (look:derives J (old P' Lookup [rn f E;rn f i;rn f q])) by (shifted mv L).
   eapply use_bump;[exact (and_right _ _ _ a0)|exact bump|exact look|].
   assert (lower:derives J (Le j (rn f i))).
   { eapply or_elim;[exact bump| |];eapply right_equality;[apply symmetry;eapply and_right,here|apply reflexive|
     apply symmetry;eapply and_right,here|apply successor_right,reflexive]. }
   eapply transitive;[|component m]. eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;exact (and_left _ _ _ look)].
   repeat first [apply reflexive|exact lower|exact (and_left _ _ _ a0)|apply ArithmeticStructuralCallBounds.pair_monotone].
 - exact (head_price J P' true _ _ _ _ _ _ _ _ m o (raw_input _ _ _ _ _ _ Y s) a0).
Defined.
Definition lambda_case G P k a E F s b y xs q d (M:derives G (ready P))
 (I:derives G (prior P (unary CAbstraction d)))
 (O:derives G (old P Tree [a;E;binary TLam s b;pair_term xs q;unary CAbstraction d]))
 (S0:derives G (rawf P Shift [k;y;binary TLam s b])) (A:derives G (aligned P k E F))
 (B:derives G (old P Tree [a;cell E xs;b;q;d])):
 derives G (new P Tree [a;F;y;pair_term xs q;unary CAbstraction d]).
Proof.
 pose (A':=after_binder G P k E F xs M A).
 eapply (ShiftPreimage.node G LamNode);[component M|exact S0|].
 intros J f x u mv Y sa sb;unfold new;rewrite fact_rename;cbn [map];rewrite ArithmeticCallSyntax.pair_rename,ArithmeticArgumentPruning.unary_rename.
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (ready P')) by (shifted mv M).
 assert (s0:derives J (rawf P' Shift [rn f k;rn f y;binary TLam (rn f s) (rn f b)])) by (shifted mv S0).
 apply (new_subject J P' _ _ _ _ _ _ _ (symmetry _ _ _ Y)),write_lam;[exact m| |].
 - eapply (head_price _ _ true);[exact m|shifted mv O|exact (raw_input _ _ _ _ _ _ Y s0)|shifted mv A].
 - eapply (child J P' true (unary CAbstraction (rn f d)));[exact m|shifted mv I|apply ArithmeticPairDeductions.right_bound|
    shifted mv B|exact sb|shifted mv A'].
Defined.
Definition app_case G P k a E F s t y q xs d ds (M:derives G (ready P))
 (I:derives G (prior P (pair_term xs (pair_term d ds))))
 (O:derives G (old P Tree [a;E;binary TApp s t;q;pair_term xs (pair_term d ds)]))
 (S0:derives G (rawf P Shift [k;y;binary TApp s t])) (A:derives G (aligned P k E F))
 (X:derives G (old P Context [xs])) (Fn:derives G (old P Tree [a;E;s;pair_term xs q;d]))
 (U:derives G (old P Children [a;E;t;xs;ds])):
 derives G (new P Tree [a;F;y;q;pair_term xs (pair_term d ds)]).
Proof.
 eapply (ShiftPreimage.node G AppNode);[component M|exact S0|].
 intros J f g u mv Y sa sb;unfold new;rewrite fact_rename;cbn [map];rewrite !ArithmeticCallSyntax.pair_rename.
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (ready P')) by (shifted mv M).
 assert (s0:derives J (rawf P' Shift [rn f k;rn f y;binary TApp (rn f s) (rn f t)])) by (shifted mv S0).
 pose (proof:=pair_term (rn f xs) (pair_term (rn f d) (rn f ds))).
 assert (ih:derives J (prior P' proof)) by (shifted mv I).
 apply (new_subject J P' _ _ _ _ _ _ _ (symmetry _ _ _ Y)),write_app;[exact m| | | |].
 - eapply (head_price _ _ true);[exact m|shifted mv O|exact (raw_input _ _ _ _ _ _ Y s0)|shifted mv A].
 - apply copy;[exact m|shifted mv X].
 - eapply (child J P' true proof);[exact m|exact ih| |shifted mv Fn|exact sa|shifted mv A].
   eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 - eapply (child J P' false proof);[exact m|exact ih| |shifted mv U|exact sb|shifted mv A].
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition nil_case G P k a E F t y (M:derives G (ready P))
 (O:derives G (old P Children [a;E;t;atom GEmpty;atom GEmpty]))
 (S0:derives G (rawf P Shift [k;y;t])) (A:derives G (aligned P k E F)):
 derives G (new P Children [a;F;y;atom GEmpty;atom GEmpty]).
Proof. apply write_nil;[exact M|exact (head_price _ _ false _ _ _ _ _ _ _ _ M O S0 A)]. Defined.
Definition cons_case G P k a E F t y q xs d ds (M:derives G (ready P)) (I:derives G (prior P (pair_term d ds)))
 (O:derives G (old P Children [a;E;t;pair_term q xs;pair_term d ds])) (S0:derives G (rawf P Shift [k;y;t]))
 (A:derives G (aligned P k E F)) (Hd:derives G (old P Tree [a;E;t;q;d])) (Tl:derives G (old P Children [a;E;t;xs;ds])):
 derives G (new P Children [a;F;y;pair_term q xs;pair_term d ds]).
Proof. apply write_cons;[exact M|exact (head_price _ _ false _ _ _ _ _ _ _ _ M O S0 A)|
 eapply (child _ _ true _ _ _ _ _ _ _ _ _ M I (ArithmeticPairDeductions.left_bound _ _ _) Hd S0 A)|
 eapply (child _ _ false _ _ _ _ _ _ _ _ _ M I (ArithmeticPairDeductions.right_bound _ _ _) Tl S0 A)]. Defined.
Print Assumptions lambda_case.
Print Assumptions app_case.
Print Assumptions cons_case.

