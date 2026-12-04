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
Definition label (v:env):=tj(v 0)(v 1)(pi(v 4)(v 5))(U(v 11)).
Definition kids (v:env):=[tj(v 0)(v 1)(v 4)(U(v 6));tj(v 3)(ext(v 1)(v 4))(v 5)(U(v 7))].
Definition numbers (v:env):list query:=[(Natural,[v 0;v 2]);(Natural,[v 3;Succ(v 2)]);
 (Natural,[v 6;v 8]);(Natural,[v 7;v 9])].
Local Abbreviation rr e op xs:=(fact(e 1)(Succ(e 0))op xs).
Theorem collect G (e v:env) c r cs h T (M:derives G(model(e 0)(e 1)(Succ(e 0))))
 (H:derives G(Depth.model(e 2)(e 3)))
 (shape:derives G(Eq(pair_term(label v)(pair_term r cs))c))
 (ls:derives G(rr e Children[cs;codes(kids v)]))(ht:derives G(Depth.tree(e 2)(e 3)c h))
 (nats:facts G(e 0)(e 1)(numbers v))(cap:derives G(Le h(e 8)))
 (equal:derives G(Eq(label v)(ProductRows.goal e T))):derives G(ProductRows.parts e).
Proof.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ equal)as [d [D [prod sort]]].
 pose(A:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ prod).
 pose(B:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ prod).
 destruct nats as [dn [sn [an [bn _]]]].
 eapply(Children.open_list _ _ _ _ _ _ _ _ _ (kids v) _ _ M H shape ls ht).
 intros J f ps move size eqps children;rewrite ProductRows.parts_ren.
 destruct(children 0 ltac:(cbn[kids length];lia))as [dom [_ hd]].
 destruct(children 1 ltac:(cbn[kids length];lia))as [body [_ hb]].
 cbn[nth kids]in dom,body;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in dom.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in body.
 pose(w:=fun i=>nth i [rn f(v 3);rn f(v 2);rn f(v 6);rn f(v 7);rn f(v 8);rn f(v 9);nth 0 ps Zero;nth 1 ps Zero]Zero).
 apply(ProductRows.put J (act f e)w).
 Ltac moved m val ident:=pose proof(m _ val)as ident;unfold ask in ident;rewrite fact_rename in ident.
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
