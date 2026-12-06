(** The wide quantifier over environments lets a lambda recurse in its
    extended environment. Both application children have smaller old codes. *)
From Stdlib Require Import List.
From ObserverContextWalk Require Export Actions.
From ObserverExpansion Require Traversal Rows.
From ObserverForwardCost Require WeightViews CostLinks.
From ManuscriptCostedContext Require Scratch PaidContext.
From ManuscriptObservationCost Require CostBounds.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticCallBounds ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Local Abbreviation aw:=(unary CAbstraction).
Definition currency (e:env):=CostLinks.Prices (e 7) (e 8) Zero.
Lemma visible G e b a E t q d p k u (I:derives G (input e b a E t q d p k)) (U:derives G(Le u (external e))):
 Rows.fits G (external e)[a;E;u].
Proof. pose (O:=and_left _ _ _ I). split;[|split;[|exact(U,tt)]]. all:
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;first[exact(field_bound _ _ _ _ _ 0 O)|exact(field_bound _ _ _ _ _ 1 O)]|apply old_fit].
Qed.
Lemma locals G z a E tag x y (F:Rows.fits G z[a;E;binary tag x y]):Rows.fits G z[a;E;x;y].
Proof. split;[exact(fst F)|split;[exact(fst(snd F))|split;[|split;[|exact tt]]]].
 all:eapply transitive;[apply ArithmeticCallBounds.forget_successor;first[exact(ArithmeticBinaryConstructors.first_bound G tag x y)|exact(ArithmeticBinaryConstructors.second_bound G tag x y)]|exact(fst(snd(snd F)))]. Qed.
Lemma weight_fields G e tag q d q' d' p k (Q:derives G(Eq q' q))(D:derives G(Eq d' d))(W:derives G(CostLinks.weight(currency e)tag q d p k)):
 derives G(CostLinks.weight(currency e)tag q' d' p k).
Proof. eapply ArithmeticFactTransport.transport;[|exact W];repeat split;first[apply eq_reflexivity|apply symmetry;assumption|exact tt]. Qed.
Ltac open_obs G e flag M I:=
 let children:=fresh in pose proof (Traversal.invert G flag (e 5)(e 3)(raw_width e)(e 6) _ _ _ _ _ _ ltac:(take M) (and_left _ _ _ I)) as children;
 unfold Traversal.children in children;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact children];unfold ArithmeticQuantifierBlocks.raise;goal_result;
 match goal with |-derives (?mat::?ctx) _=>pose (f:=fun i=>3+i);pose(mv:=Rows.under_block 3 G (e 5) mat);pose (data:=here ctx mat) end.
Ltac carry_weight mv h:=let z:=fresh in pose proof (mv _ h) as z;rewrite CostLinks.weight_ren in z;normalize_in z;clear h;rename z into h.
Ltac carry_obs mv h:=let z:=fresh in pose proof (mv _ h) as z;try unfold ObservationProgram.observes in z;rewrite fact_rename in z;cbn [map] in z;normalize_in z;clear h;rename z into h.
Ltac lift_site move c:=let z:=fresh in pose proof (lift_change _ _ _ _ _ _ _ _ move c) as z;clear c;rename z into c.
Ltac lift_shape move shape:=let z:=fresh in pose proof (PaidContext.shape_ren _ _ _ _ _ move shape) as z;cbn [map] in z;normalize_in z;clear shape;rename z into shape.
Lemma lambda G e a E A b y q d p k (M:derives G(premises e))(I:derives G(input e true a E(lam A b)q d p k))
 (shape:Rows.fits G (external e)[a;E;A;y])(cap:derives G(Le k(e 13)))(C:changes G e d true b y):
 derives G(result e true a E(lam A y)q p k).
Proof.
 pose proof (and_right _ _ _ I:derives G(CostLinks.weight(currency e)true q d p k)) as W.
 open_obs G e true M I. pose (eq_q:=and_left _ _ _ data). pose (rest:=and_right _ _ _ data).
 pose (eq_d:=and_left _ _ _ rest). pose (children:=and_right _ _ _ rest). pose proof (and_left _ _ _ children) as lt.
 pose proof (and_right _ _ _ children) as body. carry_weight mv W;carry mv M;carry mv cap;lift_shape mv shape;lift_site mv C.
 pose (weight:=weight_fields _ (act f e) true _ _ _ _ _ _ eq_q eq_d W).
 eapply WeightViews.lambda;[|exact weight|];[take M|].
 intros J g x v h move eqp eqk fm wb;clear weight;goal_result;carry move M;carry move cap;carry move lt;carry move eq_q;carry_obs move body;lift_shape move shape;lift_site move C.
 eapply cast_result;[apply eq_reflexivity|exact eq_q|exact eqp|exact eqk|].
 pose proof (left_equality _ _ _ _ (symmetry _ _ _ eqk) cap) as budget.
 eapply PaidContext.lambda;[take M|exact shape| | |exact budget].
 - eapply Scratch.mass;[| |exact fm|];[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ M))))|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ M)))|]. eapply transitive;[|exact budget].
   unfold mass_arrow;eapply transitive;[apply successor_right,ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right].
 - apply (apply_here _ _ _ _ _ _ _ _ _ _ _ _ C lt);[apply and_intro;[exact body|exact wb]|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact budget]].
Qed.
Lemma application G e a E l r x y q d p k (M:derives G(premises e))(I:derives G(input e true a E(app l r)q d p k))
 (shape:Rows.fits G (external e)[a;E;x;y])(cap:derives G(Le k(e 13)))(L:changes G e d true l x)(R:changes G e d false r y):
 derives G(result e true a E(app x y)q p k).
Proof.
 pose proof (and_right _ _ _ I:derives G(CostLinks.weight(currency e)true q d p k)) as W.
 open_obs G e false M I. pose (eq_d:=and_left _ _ _ data). pose (one:=and_right _ _ _ data). pose (two:=and_right _ _ _ one).
 pose proof (and_left _ _ _ one) as lt1. pose proof (and_left _ _ _ two) as lt2.
 pose (parts:=and_right _ _ _ two). pose (domain:=and_left _ _ _ parts). pose (both:=and_right _ _ _ parts).
 pose proof (and_left _ _ _ both) as fn. pose proof (and_right _ _ _ both) as tl.
 carry_weight mv W;carry mv M;carry mv cap;lift_shape mv shape;lift_site mv L;lift_site mv R.
 pose (weight:=weight_fields _ (act f e) true _ _ _ _ _ _ (eq_reflexivity _ _) eq_d W).
 eapply WeightViews.application;[| |exact weight|];[take M|eapply WeightViews.valid_domain;[|exact domain];take M|].
 intros J g z h j move eqk fm wf wt;goal_result;carry move M;carry move cap;carry move lt1;carry move lt2;carry_obs move fn;carry_obs move tl;lift_shape move shape;lift_site move L;lift_site move R.
 eapply cast_result;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eqk|].
 pose proof (left_equality _ _ _ _ (symmetry _ _ _ eqk) cap) as budget.
 eapply PaidContext.application;[take M|exact shape| | | |exact budget].
 - eapply Scratch.mass;[| |exact fm|];[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ M))))|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ M)))|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact budget]].
 - apply (apply_here _ _ _ _ _ _ _ _ _ _ _ _ L lt1);[apply and_intro;[exact fn|exact wf]|].
   eapply transitive;[|exact budget];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - apply (apply_here _ _ _ _ _ _ _ _ _ _ _ _ R lt2);[apply and_intro;[exact tl|exact wt]|].
   eapply transitive;[|exact budget];eapply transitive;apply ArithmeticDigitBounds.extend_left.
Qed.
Print Assumptions lambda.
Print Assumptions application.
