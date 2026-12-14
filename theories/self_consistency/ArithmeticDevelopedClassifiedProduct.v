(** The product assigned to an original operator is itself a sorted
    classifier in the fixed destination checker. Its two hidden ranks
    and their maximum are obtained from the original formation rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticAuxiliaryTypingConstructors ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticPairSquaring
 ArithmeticTypedVariable ArithmeticTypedSourceProductGrade ArithmeticTypedSourceProductTyping ArithmeticDevelopedClassifierNormal ArithmeticFusedPathDeclarationSquarePrice ArithmeticProductEndpointTyping
 ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticNumericEnvelopes ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedClassifiedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation it:=iterate.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend). Local Abbreviation small:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation raw P op vs:=(fact(syntax_table P)(Succ(syntax_bound P))op vs). Local Abbreviation ceil:=ArithmeticTypedSourceProductGrade.ceiling.
Local Abbreviation two:=ArithmeticFusedZeroBinderPrice.two. Local Abbreviation target v:=(it 1024 v).
Local Opaque iterate.
Definition mx (right:bool) x y:=invoke Maximum[Succ x;y;if right then y else Succ x].
Lemma mx_sub b x y f:subst_term f(mx b x y)=mx b(subst_term f x)(subst_term f y).
Proof. destruct b;unfold mx;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma ceil_sub a b f:subst_term f(ceil a b)=ceil(subst_term f a)(subst_term f b).
Proof. unfold ceil,ArithmeticPairSquaring.square;cbn [subst_term];rewrite ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Definition head x:=ArithmeticNumericEnvelopes.head_limit(Succ x).
Lemma head_sub x f:subst_term f(head x)=head(subst_term f x).
Proof. unfold head;rewrite ArithmeticNumericEnvelopes.head_limit_subst;reflexivity. Qed.
Local Ltac lift m H law:=let a:=fresh in pose proof(m _ H)as a;rewrite law in a;exact a.
Local Ltac base H:=eapply transitive;[exact H|apply increasing].
Definition offer G Z n C U B X:=forall J f c,mv G J f->derives J(ty(rename_parameters f Z)(rn f n)(rn f C)(pi(rn f U)(rn f B))(srt c))->derives J(rename_formula f X).
Theorem formed G Q Z v n C t U B a av b bv X (mq:derives G(conditions Q))(mz:derives G(conditions Z))(inside:derives G(incl Q Z))
 (sq:derives G(small Q v))(rz:derives G(radius v Z))(original:derives G(ty Q n C t(pi U B)))
 (domain:derives G(ty Q n C U(srt a)))(codomain:derives G(ty Q(Succ n)(xt C U)B(srt b)))
 (ra:derives G(raw Q Natural[a;av]))(rb:derives G(raw Q Natural[b;bv]))(go:offer G Z n C U B X):derives G X.
Proof.
 pose(norm:=ArithmeticDevelopedClassifierNormal.fixed _ _ _ _ _ _ _ _ mq mz sq rz original).
 pose(parts:=ArithmeticTypedSourceProductTyping.normal_children _ _ _ _ _ mz norm).
 pose(da:=ArithmeticTypedSourceTransfer.auxiliary G Q Z ArithmeticNormalizedProgram.Typing _ inside domain).
 pose(cb:=ArithmeticTypedSourceTransfer.auxiliary G Q Z ArithmeticNormalizedProgram.Typing _ inside codomain).
 clearbody da cb. change(derives G(ty Z n C U(srt a)))in da. change(derives G(ty Z(Succ n)(xt C U)B(srt b)))in cb.
 pose(na:=ArithmeticTypedSourceTransfer.numeric G Q Z _ _ inside ra). pose(nb:=ArithmeticTypedSourceTransfer.numeric G Q Z _ _ inside rb).
 assert(num:forall vals (h:derives G(raw Q Natural vals)) i,derives G(Le(nth i vals Zero)v)).
 {intros vals h i;eapply transitive;[apply reflects;exact(field_bound _ _ _ _ _ i h)|exact(and_left _ _ _ sq)]. }
 pose(aa:=num _ ra 0). pose(bb:=num _ rb 0). pose(an:=num _ ra 1). pose(bn:=num _ rb 1).
 assert(am:forall flag,derives G(Le(mx flag av bv)(syntax_bound Z))).
 {intro flag. pose(h0:=two(mx flag)_ (mx_sub flag)eq_refl G av bv v an bn).
  eapply transitive;[exact h0|]. eapply transitive;[|exact(and_left _ _ _ rz)].
  apply(height_monotone _ 3413);destruct flag;vm_compute;lia. }
 assert(hn:derives G(Le(head av)(syntax_bound Z))).
 {eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one head _ head_sub eq_refl G av v an)|eapply transitive;[|exact(and_left _ _ _ rz)];apply(height_monotone _ 3413);vm_compute;lia]. }
 pose(g:=ArithmeticTypedSourceProductGrade.construct G _ _ a av b bv(original_model _ _ mz)na nb hn(am false)(am true)).
 assert(maxb:derives G(Le(ceil a b)(target v))).
 {eapply transitive;[exact(two ceil _ ceil_sub eq_refl G a b v aa bb)|apply height_monotone;vm_compute;lia]. }
 assert(code:forall i,derives G(Le(nth i[n;C;t;pi U B]Zero)(target v))).
 {intro i;base(transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing _ i original)(and_right _ _ _ sq)). }
 assert(room:derives G(And(Le(it 256(target v))(syntax_bound Z))(Le(it 256(target v))(normal_bound Z)))).
 {rewrite <-iterate_add;apply and_intro;eapply transitive;[apply(height_monotone _ 3413);lia|exact(and_left _ _ _ rz)|apply(height_monotone _ 3413);lia|exact(and_right _ _ _ rz)]. }
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact g];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?C0) _=>pose(f:=fun i=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(syntax_bound Z)A);pose(data:=here C0 A)end.
 pose(P:=rename_parameters f Z). pose(c:=Var 1). pose(cv:=Var 0).
 pose proof(m _ maxb)as mx0;cbn [rename_formula]in mx0;rewrite ArithmeticTypedSourceProductGrade.ceiling_rename,iterate_rename in mx0.
 pose proof(m _ room)as rr;cbn [rename_formula]in rr;repeat rewrite iterate_rename in rr.
 pose proof(m _ da)as d0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in d0.
 pose proof(m _ cb)as c0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in c0.
 pose proof(m _ (and_left _ _ _ parts))as du;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in du.
 pose proof(m _ (and_right _ _ _ parts))as bc;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in bc.
 eapply(go _ f c m);eapply and_left;eapply(ArithmeticProductEndpointTyping.product _ P(target(rn f v))(rn f n)(rn f C)(rn f U)(rn f B)(rn f a)(rn f av)(rn f b)(rn f bv)c cv).
 - lift m mz conditions_rename.
 - exact(and_left _ _ _ rr).
 - exact(and_right _ _ _ rr).
 - pose proof(m _ (code 0))as k;cbn [rename_formula nth]in k;rewrite iterate_rename in k;exact k.
 - pose proof(m _ (code 1))as k;cbn [rename_formula nth]in k;rewrite iterate_rename in k;exact k.
 - pose proof(m _ (code 3))as k;cbn [rename_formula nth]in k;rewrite iterate_rename,ArithmeticBinaryConstructors.binary_rename in k;exact k.
 - eapply transitive;[exact(and_left _ _ _ data)|exact mx0].
 - apply and_intro;assumption.
 - apply and_intro;assumption.
 - lift m na fact_rename.
 - lift m nb fact_rename.
 - exact(and_left _ _ _ (and_right _ _ _ data)).
 - exact(and_right _ _ _ (and_right _ _ _ data)).
Qed.
End ArithmeticDevelopedClassifiedProduct.
Print Assumptions ArithmeticDevelopedClassifiedProduct.formed.
