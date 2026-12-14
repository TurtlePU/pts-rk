(** Invert the actual transformed redex. The offset is constant under lambda,
    whereas the cut exposes the specific Shift used by the physical body. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView ArithmeticBinaryConstructors ArithmeticDomainSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticEquality.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptErasureSubstitute Require FullNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation image:=CutSpine.act_term.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Definition model_for (cut:bool)(e:env):=if cut then model(e 5)(e 6)(Succ(e 5))
 else ArithmeticOffsetShiftProgram.model(e 19)(e 6)(Succ(e 5))(e 20)(Succ(e 19)).
Definition lift (cut:bool)(e:env) z l:=if cut then fact(e 6)(Succ(e 5))Shift[Zero;z;l] else Eq z l.
Lemma model_ren cut e f:rename_formula f(model_for cut e)=model_for cut(act f e).
Proof. destruct cut;unfold model_for;[rewrite model_rename|rewrite ArithmeticOffsetShiftProgram.model_rename];reflexivity. Qed.
Lemma image_ren cut e k z s x f:rename_formula f(image cut e k z s x)=image cut(act f e)(rn f k)(rn f z)(rn f s)(rn f x).
Proof. destruct cut;unfold image,ArithmeticOffsetShiftProgram.fact;rewrite fact_rename;reflexivity. Qed.
Local Lemma offset G q e k z s t y Z(M:derives G(model_for false e))(edge:derives G(image false e k z(binary(tag q)s t)y))
 (use:forall J f x v,mv G J f->derives J(Eq(rn f y)(binary(tag q)x v))->
 derives J(image false(act f e)(rn f k)(rn f z)(rn f s)x)->derives J(image false(act f e)(next q(rn f k))(rn f z)(rn f t)v)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(out:=ArithmeticOffsetShiftNodeView.node_view G q(e 19)(e 6)(Succ(e 5))(e 20)k z s t y M edge).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact out].
 match goal with |-derives (?F::?J) _=>pose(row:=here J F);
 pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(e 19)F)end.
 apply(use _ _ (Var 1)(Var 0)m);first[exact(and_left _ _ _ row)|exact(and_left _ _ _(and_right _ _ _ row))|exact(and_right _ _ _(and_right _ _ _ row))].
Qed.
Local Lemma app G cut e k z s t y Z(M:derives G(model_for cut e))(edge:derives G(image cut e k z(ap s t)y))
 (use:forall J f x v,mv G J f->derives J(Eq(rn f y)(ap x v))->
 derives J(image cut(act f e)(rn f k)(rn f z)(rn f s)x)->derives J(image cut(act f e)(rn f k)(rn f z)(rn f t)v)->
 derives J(rename_formula f Z)):derives G Z.
Proof. destruct cut;[exact(FullNodes.application _ _ _ _ _ _ _ _ _ M edge use)|exact(offset _ AppNode _ _ _ _ _ _ _ M edge use)]. Qed.
Local Lemma binder G cut e k z s t y Z(M:derives G(model_for cut e))(edge:derives G(image cut e k z(lam s t)y))
 (use:forall J f x v l,mv G J f->derives J(Eq(rn f y)(lam x v))->derives J(lift cut(act f e)(rn f z)l)->
 derives J(image cut(act f e)(rn f k)(rn f z)(rn f s)x)->derives J(image cut(act f e)(Succ(rn f k))l(rn f t)v)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct cut;[exact(FullNodes.inspect _ LamNode _ _ _ _ _ _ _ _ M edge use)|].
 eapply(offset _ LamNode _ _ _ _ _ _ _ M edge);intros J f x v m shape left right.
 exact(use J f x v(rn f z)m shape(eq_reflexivity _ _)left right).
Qed.
Theorem read G cut e k z A s u x Z(M:derives G(model_for cut e))(row:derives G(image cut e k z(ap(lam A s)u)x))
 (use:forall J f A' s' u' l,mv G J f->derives J(Eq(rn f x)(ap(lam A' s')u'))->derives J(lift cut(act f e)(rn f z)l)->
 derives J(image cut(act f e)(rn f k)(rn f z)(rn f A)A')->
 derives J(image cut(act f e)(Succ(rn f k))l(rn f s)s')->derives J(image cut(act f e)(rn f k)(rn f z)(rn f u)u')->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(app G cut e k z(lam A s)u x Z M row);intros J f fn arg move shape left right.
 rewrite binary_rename in left;pose proof(move _ M)as bank;rewrite model_ren in bank.
 eapply(binder _ cut(act f e)(rn f k)(rn f z)(rn f A)(rn f s)fn _ bank left);intros I g A' s' l m head lifted dom body.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;set(j:=fun i=>g(f i)).
 pose proof(m _ shape)as outer;cbn[rename_formula]in outer;rewrite binary_rename,rename_term_comp in outer.
 pose(full:=transitivity _ _ _ _ outer(binary_equal _ _ _ _ _ _ head(eq_reflexivity _ _))).
 pose proof(m _ right)as argrow;rewrite image_ren in argrow.
 unfold act,RoundLogic.mapped in lifted,dom,body,argrow;cbv beta in lifted,dom,body,argrow.
 repeat rewrite rename_term_comp in lifted,dom,body,argrow.
 apply(use I j A' s'(rn g arg)l(ArithmeticSourceStageSelection.compose _ _ _ _ _ move m));try exact full.
 all:destruct cut;unfold lift,image,ArithmeticOffsetShiftProgram.fact,act,RoundLogic.mapped in *;cbv beta in *;repeat rewrite rename_term_comp in *;assumption.
Qed.
Print Assumptions read.
