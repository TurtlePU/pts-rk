(** Binary constructors for the composition induction. The two mapped lists
    and the shifted substitution argument come from the three actual rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticRawReplacementNodeView ArithmeticRawInterchangeOperations
 ArithmeticNumericConstructors ArithmeticFusedIndexedCompositionSyntax ArithmeticFusedIndexedNestedLift ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedIndexedCompositionNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Module C:=ArithmeticFusedIndexedCompositionSyntax.ArithmeticFusedIndexedCompositionSyntax.
Module S0:=C.S0. Module T:=C.T. Module R:=C.R.
Module O:=ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Module Rv:=ArithmeticRawReplacementNodeView.ArithmeticRawReplacementNodeView.
Module Sv:=ArithmeticSubstitutionNodeView.ArithmeticSubstitutionNodeView.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Local Abbreviation rn:=rename_term. Local Abbreviation up3:=(fun j:nat=>3+j).
Local Abbreviation leftpoint q P n E a b x xa xb D :=(Rv.point q (S0.raw_table P) (Succ (S0.bound P)) n E a b x xa xb D).
Local Abbreviation rightpoint q P d w a b y ya yb v :=(Sv.point q (S0.completion_table P) (Succ (S0.completion_bound P)) d w a b y ya yb v).
Local Abbreviation rp P n E t x:=(T.raw P R.Replace [n;E;t;x]).
Local Abbreviation sub P d w h y:=(T.target P Substitute [d;w;h;y]).
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition combine G q P tab n d w E F a b x h y xa xb D ha hb Z ya yb v
 (m:derives G (C.models P tab)) (ia:derives G (C.at_code P tab a)) (ib:derives G (C.at_code P tab b))
 (dn:derives G (Le d n)) (rel:derives G (C.rel P tab d w E F)) (lp:derives G (leftpoint q P n E a b x xa xb D))
 (rp0:derives G (leftpoint q P (Succ n) F a b h ha hb Z)) (sp:derives G (rightpoint q P d w ha hb y ya yb v)):
 derives G (Eq y x).
Proof.
 pose proof (and_left _ _ _ m) as mp. pose proof (and_right _ _ _ m) as mq.
 eapply transitivity;[field sp|]. eapply transitivity;[apply binary_equal|apply symmetry;field lp].
 - eapply (C.use_at G P tab a n d w E F xa ha ya);[exact ia|].
   repeat first[exact dn|exact rel|field lp|field rp0|field sp|apply and_intro].
 - destruct q.
   1,2: eapply (C.use_at G P tab b (Succ n) (Succ d) v (T.lifted D) (T.lifted Z) xb hb yb);[exact ib|].
   1,2: apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone;exact dn|apply and_intro;[|apply and_intro;[field lp|apply and_intro;[field rp0|field sp]]]].
   1,2: eapply (ArithmeticFusedIndexedNestedLift.binder G (C.checker P tab) E d w F D Z v);[exact mq| | | |].
   1,5: apply and_intro;[|apply and_intro;[exact rel|apply and_intro;[eapply O.map_fact;[exact mp|field lp]|apply and_intro;[eapply O.map_fact;[exact mp|field rp0]|field sp]]]].
   all: first[solve[eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact dn|apply ArithmeticDiscreteOrder.reflects;
            exact (ArithmeticCheckerFacts.field_bound G _ _ _ [Succ n;T.lifted D;b;xb] 0 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ lp))))]]|
     solve[apply ArithmeticDiscreteOrder.reflects;first[exact (ArithmeticCheckerFacts.field_bound G _ _ _ [Succ n;T.lifted D;b;xb] 1 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ lp))))|
            exact (ArithmeticCheckerFacts.field_bound G _ _ _ [Succ (Succ n);T.lifted Z;b;hb] 1 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rp0))))]]|
     solve[eapply ArithmeticNumericConstructors.zero;[exact (O.completion_model _ _ mp)|exact (C.N.zero_guard _ _ (S0.naturality_conditions _ _ mp))]]|idtac].
   eapply (C.use_at G P tab b n d w E F xb hb yb);[exact ib|].
   apply and_intro;[exact dn|apply and_intro;[exact rel|apply and_intro;[field lp|apply and_intro;[field rp0|]]]].
   eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ sp)))].
   repeat first[split|apply symmetry;exact (and_left _ _ _ (and_right _ _ _ sp))|apply eq_reflexivity|exact tt].
Defined.
Definition raw_view G P q n E a b x goal (m:derives G (S0.conditions P)) (r:derives G (rp P n E (binary (tag q) a b) x))
 (go:forall H f,V.move G H f->forall xa xb D,derives H (leftpoint q (S0.rename_parameters f P) (rn f n) (rn f E) (rn f a) (rn f b) (rn f x) xa xb D)->
 derives H (rename_formula f goal)):derives G goal.
Proof.
 pose proof (Rv.node_view G q _ _ _ _ n E a b x (O.raw_model _ _ m) r) as view0.
 eapply eliminate;[|exact view0];unfold raise;apply (go _ up3 (V.raised 3 _ G _) (Var 2) (Var 1) (Var 0)).
 rewrite <-S0.bound_rename;apply here.
Defined.
Definition sub_view G P q d w a b y goal (m:derives G (S0.conditions P)) (s:derives G (sub P d w (binary (tag q) a b) y))
 (go:forall H f,V.move G H f->forall ya yb v,derives H (rightpoint q (S0.rename_parameters f P) (rn f d) (rn f w) (rn f a) (rn f b) (rn f y) ya yb v)->
 derives H (rename_formula f goal)):derives G goal.
Proof.
 pose proof (Sv.node_view G q _ _ d w a b y (O.completion_model _ _ m) s) as view0.
 eapply eliminate;[|exact view0];unfold raise;apply (go _ up3 (V.raised 3 _ G _) (Var 2) (Var 1) (Var 0));apply here.
Defined.
Definition data q P tab n d w E F a b x h y:=And (C.models P tab) (And (C.at_code P tab a)
 (And (C.at_code P tab b) (C.fields P tab (binary (tag q) a b) n d w E F x h y))).
Lemma data_ren q P tab n d w E F a b x h y f:rename_formula f (data q P tab n d w E F a b x h y)=
 data q (S0.rename_parameters f P) (rn f tab) (rn f n) (rn f d) (rn f w) (rn f E) (rn f F) (rn f a) (rn f b) (rn f x) (rn f h) (rn f y).
Proof. unfold data;cbn [rename_formula];rewrite C.models_ren,!C.at_ren,C.fields_ren,binary_rename;reflexivity. Qed.
Lemma left_ren q P n E a b x xa xb D f:rename_formula f (leftpoint q P n E a b x xa xb D)=
 leftpoint q (S0.rename_parameters f P) (rn f n) (rn f E) (rn f a) (rn f b) (rn f x) (rn f xa) (rn f xb) (rn f D).
Proof. rewrite Rv.point_rename;cbn [rename_term];rewrite S0.bound_rename;reflexivity. Qed.
Definition from_both G q P tab n d w E F a b x h y xa xb D ha hb Z
 (known:derives G (data q P tab n d w E F a b x h y)) (lp:derives G (leftpoint q P n E a b x xa xb D))
 (rr:derives G (leftpoint q P (Succ n) F a b h ha hb Z)):derives G (Eq y x).
Proof.
 assert (sy:derives G (sub P d w (binary (tag q) ha hb) y)).
 { eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ known)))))))];repeat first[split|exact (and_left _ _ _ rr)|apply eq_reflexivity|exact tt]. }
 eapply (sub_view G P q d w ha hb y);[exact (and_left _ _ _ (and_left _ _ _ known))|exact sy|].
 intros H f mv ya yb v sp;pose proof (mv _ known) as mm;rewrite data_ren in mm.
 pose proof (mv _ lp) as lp2;rewrite left_ren in lp2. pose proof (mv _ rr) as rr2;rewrite left_ren in rr2.
 eapply (combine _ q (S0.rename_parameters f P) (rn f tab) (rn f n) (rn f d) (rn f w) (rn f E) (rn f F)
    (rn f a) (rn f b) (rn f x) (rn f h) (rn f y) (rn f xa) (rn f xb) (rn f D) (rn f ha) (rn f hb) (rn f Z) ya yb v);
 [field mm|field mm|field mm|field mm|field mm|exact lp2|exact rr2|exact sp].
Defined.
Definition from_left G q P tab n d w E F a b x h y xa xb D
 (known:derives G (data q P tab n d w E F a b x h y)) (lp:derives G (leftpoint q P n E a b x xa xb D)):derives G (Eq y x).
Proof.
 eapply (raw_view G P q (Succ n) F a b h);[exact (and_left _ _ _ (and_left _ _ _ known))|field known|].
 intros H f mv ha hb Z rr;pose proof (mv _ known) as mm;rewrite data_ren in mm.
 pose proof (mv _ lp) as lp2;rewrite left_ren in lp2.
 eapply from_both;[exact mm|exact lp2|exact rr].
Defined.
Definition node G q P tab n d w E F a b x h y (known:derives G (data q P tab n d w E F a b x h y)):derives G (Eq y x).
Proof.
 eapply (raw_view G P q n E a b x);[exact (and_left _ _ _ (and_left _ _ _ known))|field known|].
 intros H f mv xa xb D lp;pose proof (mv _ known) as mm;rewrite data_ren in mm.
 eapply from_left;[exact mm|exact lp].
Defined.
End ArithmeticFusedIndexedCompositionNodes.
Print Assumptions ArithmeticFusedIndexedCompositionNodes.node.
