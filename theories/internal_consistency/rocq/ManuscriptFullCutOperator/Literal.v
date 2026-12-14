From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require Children ProductRows.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCheckerRules.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
From ManuscriptFormationGraph Require LiteralProduct.
From ManuscriptFullCutOperator Require Witness.
Local Abbreviation label:=LiteralProduct.label.
Local Abbreviation kids:=LiteralProduct.kids.
Local Abbreviation numbers:=LiteralProduct.numbers.
Definition remaining (v:env):list query:=[(Context,[v 2;v 1]);(Scope,[v 2;v 4]);
 (Scope,[Succ(v 2);v 5]);(Maximum,[Succ(v 8);v 9;v 10]);(Natural,[v 11;v 10])].
Local Abbreviation rr e op xs:=(fact(e 1)(Succ(e 0))op xs).
Theorem collect G (e v:env) c r cs h T (M:derives G(model(e 0)(e 1)(Succ(e 0))))
 (H:derives G(Depth.model(e 2)(e 3)))
 (shape:derives G(Eq(pair_term(label v)(pair_term r cs))c))
 (ls:derives G(rr e Children[cs;codes(kids v)]))(ht:derives G(Depth.tree(e 2)(e 3)c h))
 (nats:facts G(e 0)(e 1)(numbers v))(other:facts G(e 0)(e 1)(remaining v))(cap:derives G(Le h(e 8)))
 (equal:derives G(Eq(label v)(ProductRows.goal e T))):derives G(Witness.parts e).
Proof.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ equal)as [d [D [prod sort]]].
 pose(A:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ prod).
 pose(B:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ prod).
 destruct other as [ctx [aa [bb [mm [mx _]]]]].
 destruct nats as [dn [sn [an [bn _]]]].
 eapply(Children.open_list _ _ _ _ _ _ _ _ _ (kids v) _ _ M H shape ls ht).
 intros J f ps move size eqps children;rewrite Witness.parts_ren.
 destruct(children 0 ltac:(cbn[kids length];lia))as [dom [_ hd]].
 destruct(children 1 ltac:(cbn[kids length];lia))as [body [_ hb]].
 cbn[nth kids]in dom,body;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in dom.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in body.
 pose(w:=fun i=>nth i [rn f(v 3);rn f(v 2);rn f(v 6);rn f(v 7);rn f(v 8);rn f(v 9);nth 0 ps Zero;nth 1 ps Zero;rn f(v 10);rn f(v 11)]Zero).
 apply(Witness.put J (act f e)w);apply and_intro.
 Ltac moved m val ident:=pose proof(m _ val)as ident;unfold ask in ident;rewrite fact_rename in ident.
 2:{ moved move ctx cx. moved move aa sa. moved move bb sb. moved move mm maxrow. moved move mx maxcode.
     unfold Witness.rest;cbn [ArithmeticClauseInvariant.formulas].
     apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(move _ D)cx)|].
     apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(move _ A)sa)|].
     apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(move _ B)sb)|].
     exact(and_intro _ _ _ maxrow(and_intro _ _ _ maxcode(eq_reflexivity _ _))). }
 moved move dn nd. moved move sn ns. moved move an na. moved move bn nb.
 unfold ProductRows.data;cbn[ArithmeticClauseInvariant.formulas].
 apply and_intro;[eapply two_equal;[exact(move _ d)|apply eq_reflexivity|exact nd]|].
 apply and_intro;[exact ns|]. apply and_intro;[exact na|]. apply and_intro;[exact nb|].
 apply and_intro;[eapply two_equal;[apply eq_reflexivity| |exact dom]|].
 - apply ArithmeticTypedSourceApplicationRules.tj_equal;[exact(move _ d)|exact(move _ D)|exact(move _ A)|apply eq_reflexivity].
 - apply and_intro;[eapply two_equal;[apply eq_reflexivity| |exact body]|].
   + apply ArithmeticTypedSourceApplicationRules.tj_equal;[apply eq_reflexivity| |exact(move _ B)|apply eq_reflexivity].
     apply ArithmeticBinaryConstructors.binary_equal;[exact(move _ D)|exact(move _ A)].
   + apply and_intro;[exact(Children.below_mono _ _ _ _ _ _ hd(move _ cap))|].
     apply and_intro;[exact(Children.below_mono _ _ _ _ _ _ hb(move _ cap))|apply eq_reflexivity].
Qed.
Print Assumptions collect.
