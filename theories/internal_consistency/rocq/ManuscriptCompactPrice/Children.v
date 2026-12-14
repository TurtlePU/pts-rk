(** Pay the seven visible fields of each physical typing child.  Lambda
    extends the two telescopes, and application rebuilds the operator type. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCallBounds ArithmeticAdditionOrder
 ArithmeticSuccessorDeductions ArithmeticNumericFiniteModel ArithmeticMaximumFunctionality ArithmeticPairDeductions.
From ManuscriptCompactPrice Require Budget.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptOperandWeakening Require Install Conversion.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Lemma stored G tag xs i b (index:i<length xs)(h:le G(node tag xs)b):le G(Succ(nth i xs Zero))b.
Proof. exact(transitive _ _ _ _ (child_code G tag xs i index) h). Qed.
Local Lemma number_value G W R x y (raw:derives G(model W R(Succ W)))(row:derives G(fact R(Succ W)Natural[x;y])):le G y x.
Proof. exact(ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ raw(and_left _ _ _ row)(and_right _ _ _ row)). Qed.
Local Ltac bounds fields slot :=
 first [assumption | solve[apply fields;cbn;auto 9]
 | exact(ArithmeticCallBounds.forget_successor _ _ _(slot 0 ltac:(cbn;lia)))
 | exact(ArithmeticCallBounds.forget_successor _ _ _(slot 1 ltac:(cbn;lia)))
 | exact(ArithmeticCallBounds.forget_successor _ _ _(slot 2 ltac:(cbn;lia)))
 | exact(ArithmeticCallBounds.forget_successor _ _ _(slot 3 ltac:(cbn;lia)))
 | exact(ArithmeticCallBounds.forget_successor _ _ _(slot 4 ltac:(cbn;lia)))
 | exact(ArithmeticCallBounds.forget_successor _ _ _(slot 5 ltac:(cbn;lia)))
 | exact(ArithmeticCallBounds.forget_successor _ _ _(slot 6 ltac:(cbn;lia)))
 | exact(ArithmeticCallBounds.forget_successor _ _ _(slot 7 ltac:(cbn;lia)))].
Local Ltac tree_price fields slot :=
 lazymatch goal with
 | |- derives ?G (Le (pair_term ?x ?y)(Budget.layer ?k ?z ?j)) =>
   let i:=eval compute in (k-7)%nat in
   apply (Budget.pair_layer G z j i);tree_price fields slot
 | |- derives ?G (Le ?x (Budget.layer ?k ?z ?j)) =>
   eapply transitive with (t:=Budget.price z j);
    [first [apply Budget.atom_fits|solve[bounds fields slot]]|apply (Budget.layer_le G z j 0 k);lia]
 end.
Local Ltac child_field fields slot :=
 first [solve[apply (Budget.next _ _ _ 0 _ ltac:(lia));bounds fields slot]
 |solve[apply (Budget.next _ _ _ 7 _ ltac:(lia));
    eapply transitive;[apply ArithmeticPairDeductions.left_bound|];apply Budget.pair_layer;bounds fields slot]
 |solve[apply (Budget.next _ _ _ 49 _ ltac:(lia));
   unfold prod,ap,sort,TypingProgram.extend,binary,unary;tree_price fields slot]].
Local Lemma child_fields G W R z j k a i ys
 (raw:derives G(model W R(Succ W))) (rows:premises G R(Succ W)(original k a))
 (hit:nth_error(recursive_rows k a)i=Some(ArithmeticCheckerProgram.Rule,ys))
 (fields:Install.fit G(Budget.price z j)(snd(head_row k a))):Install.fit G(Budget.price z(Succ j))ys.
Proof.
 destruct k;destruct i as [|[|[|[|[|i]]]]];cbn in hit;try discriminate;inversion hit;subst ys;
 cbn [head_row typing snd] in fields.
 all: pose proof (Install.at_field _ _ _ fields 3) as key;cbn [nth] in key;
   lazymatch type of key with derives _ (Le(node ?tag ?xs)_) =>
     pose(slot:=fun i h=>stored G tag xs i _ h key) end.
 all: try (pose proof(number_value _ _ _ _ _ raw(rows 0 _ _ eq_refl))as n1;
           pose proof(number_value _ _ _ _ _ raw(rows 1 _ _ eq_refl))as n2;
           pose proof(transitive _ _ _ _ n1 (ArithmeticCallBounds.forget_successor _ _ _(slot 0 ltac:(cbn;lia)))) as grade1;
           pose proof(transitive _ _ _ _ n2 (ArithmeticCallBounds.forget_successor _ _ _(slot 1 ltac:(cbn;lia)))) as grade2).
 all: try (pose proof(ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ raw(rows 2 _ _ eq_refl)) as mv;
           pose proof(ArithmeticMaximumFunctionality.least _ _ _ _ _ mv
              (transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _ n1)(slot 0 ltac:(cbn;lia))) grade2)as rankfit).
 all: repeat apply Conversion.cons_fit;try solve[apply Conversion.nil_fit];try solve[child_field fields slot].
Qed.
Theorem at_child G W R z j k a i ys
 (raw:derives G(model W R(Succ W))) (rows:premises G R(Succ W)(original k a))
 (hit:nth_error(recursive_rows k a)i=Some(ArithmeticCheckerProgram.Rule,ys))
 (fit:Install.fit G(Budget.price z j)(snd(head_row k a)))
 (count:le G(Add j(nth 3(snd(head_row k a))Zero))z):
 (le G(Add(Succ j)(nth 3 ys Zero))z * Install.fit G(Budget.price z(Succ j))ys)%type.
Proof.
 split;[|exact(child_fields _ _ _ _ _ _ _ _ _ raw rows hit fit)].
 eapply transitive;[|exact count].
 eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone;exact(TypingInduction.decreases _ _ _ _ _ hit).
Qed.
Print Assumptions at_child.
