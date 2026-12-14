(** Allocate both intermediate original models and return the written proof
    in arbitrary supplied destination models at the elementary receiving width. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalModelExistence ArithmeticSourceStageSelection
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticFiniteSetActions.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptSignedShift Require Export Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap t:=(ArithmeticFiniteSetActions.capacity(Succ t)).
Lemma raw_table G B Z (go:forall J f,TypingViews.moves G J f->forall R,derives J(Le R(cap(rn f B)))->
 derives J(model(rn f B)R(Succ(rn f B)))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G B(Succ B))|].
 match goal with |-derives (?A::?J) _=>exact(go _ S (ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)
 (and_left _ _ _(here J A))(and_right _ _ _(here J A)))end. Qed.
Lemma scratch G b x Z (go:forall J f,TypingViews.moves G J f->forall M X,
 derives J(model(rn f b)M(Succ(rn f b)))->derives J(model(rn f x)X(Succ(rn f x)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(raw_table G b);intros J f m M mb m0.
 eapply(raw_table J(rn f x));intros K g l X xb x0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(l _ m0)as m1;rewrite model_rename in m1;cbn[rename_term]in m1.
 rewrite !ArithmeticEquality.rename_term_comp in m1,x0.
 exact(go _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m l) _ _ m1 x0).
Qed.
Theorem at_receiver G V H W R z U P T L b n e s t k s' t'
 (v:derives G(Le V z))(w:derives G(Le W z))(u:derives G(Le(receiver z)U))(d:derives G(Le(receiver z)T))
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model T P(Succ U)L))
 (kn:derives G(Le k n))(eqn:derives G(ShiftFrame.raw V H(op(kind_of b))[n;e;s;t]))
 (sx:derives G(graph W R k s s'))(ty:derives G(graph W R k t t')):
 derives G(written T L b n e s' t').
Proof.
 eapply(scratch G(middle z)(shifts z));intros J f m M X m0 x0;rewrite written_ren.
 unfold middle,shifts in m0,x0;rewrite !ArithmeticTermTowerBounds.iterate_rename in m0,x0.
 pose(a:=params(rn f V)(rn f H)(rn f W)(rn f R)(rn f z) M X(rn f U)(rn f P)(rn f T)(rn f L)).
 assert(F:derives J(setup a)).
 { apply ready;[exact(m _ v)|exact(m _ w)| | |].
   - pose proof(m _ u)as q;cbn[rename_formula]in q;unfold receiver,shifts,middle in q;rewrite !ArithmeticTermTowerBounds.iterate_rename in q;exact q.
   - pose proof(m _ d)as q;cbn[rename_formula]in q;unfold receiver,shifts,middle in q;rewrite !ArithmeticTermTowerBounds.iterate_rename in q;exact q.
   - pose proof(m _ raw)as r;pose proof(m _ dst)as p;rewrite model_rename in r,p.
     pose proof(m _ old)as h;pose proof(m _ six)as l;rewrite TypingViews.model_ren in h,l.
     exact(and_intro _ _ _ h(and_intro _ _ _ r(and_intro _ _ _ m0(and_intro _ _ _ x0(and_intro _ _ _ p l))))). }
 eapply(Endpoint.original _ a b(rn f n)(rn f e)(rn f s)(rn f t)(rn f k)(rn f s')(rn f t')F(m _ kn)).
 all:first[pose proof(m _ eqn)as h;unfold ShiftFrame.raw in h;rewrite fact_rename in h;exact h|
 pose proof(m _ sx)as h;unfold graph,ShiftFrame.raw in h;rewrite fact_rename in h;exact h|
 pose proof(m _ ty)as h;unfold graph,ShiftFrame.raw in h;rewrite fact_rename in h;exact h].
Qed.
Print Assumptions at_receiver.
