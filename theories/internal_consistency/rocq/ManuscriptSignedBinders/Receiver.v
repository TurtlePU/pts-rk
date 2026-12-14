(** Compact the two real parent erasures and the two signed child rows at a
    price determined by the visible annotated inputs and the two child keys.
    Publish in the prescribed raw/six receiver. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedBinders Require Church.
From ManuscriptCompactGuards Require Guards.
From ManuscriptUntaggedEquality Require StageAllocation StagePrices ProductShell.
From AgreementIntegration Require AgreementProductView AgreementRebase.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptFinalConv Require Evidence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation er:=ErasureFunctionViews.erases.
Local Abbreviation prod:=TypingProgram.prod.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).

Lemma post G W R V H U P S K cap n A B
 (o:derives G(raw W R))(h:derives G(six V H W R))(d:derives G(raw U P))(k:derives G(six S K U P))
 (wu:le G W U)(vs:le G V S)(paid:le G V cap)(out:derives G(Evidence.packet V H V n A B)):
 derives G(Evidence.packet S K cap n A B).
Proof.
 eapply(Evidence.read _ _ _ _ _ _ _ _ out);intros J f m x y ep rows;rewrite Evidence.moved.
 pose proof(m _ o)as a;pose proof(m _ d)as b;rewrite model_rename in a,b.
 pose proof(m _ h)as c;pose proof(m _ k)as v;rewrite TypingViews.model_ren in c,v.
 pose(copy:=fun op xs=>AgreementRebase.store J _ _ _ _ _ _ _ _ op xs a b(m _ wu)c v(m _ vs)).
 pose(L:=and_left _ _ _ rows);pose(rest:=and_right _ _ _ rows).
 exact(Evidence.put _ _ _ _ _ _ _ _ _ ep(copy _ _ L)(copy _ _(and_left _ _ _ rest))
 (copy _ _(and_left _ _ _(and_right _ _ _ rest)))(transitive _ _ _ _(and_right _ _ _(and_right _ _ _ rest))(m _ paid))).
Qed.

Section Paid.
Context (G:list formula)(W R V H z i j n A A' B B' L U x y s t ep eb b:term).
Let X:=prod i j A B.
Let Y:=prod i j A' B'.
Context (old:derives G(raw W R))(src:derives G(six V H W R))
 (lc:derives G(er V H n X L))(rc:derives G(er V H n Y U))
 (op:derives G(Evidence.rows V H ep n A A' x y ep))(body:derives G(Evidence.rows V H eb(Succ n)B B' s t eb)).
Context (depth:le G(Succ n)b)(fields:forall i,i<8->le G(nth i[A;A';B;B';X;Y;ep;eb]Zero)b)
 (fee:le G(it 7100 b)z)(rw:le G z W)(sw:le G z V).
Theorem write:derives G(Evidence.packet V H z n X Y).
Proof.
 eapply(StageAllocation.allocate G(it 290 b));intros J f m R0 H0 P K F _ _.
 rewrite Evidence.moved.
 rewrite ArithmeticTermTowerBounds.iterate_rename in F.
 pose(bb:=rn f b). pose(w:=it 290 bb). pose(p:=StageAllocation.params w R0 H0 P K).
 pose(r0:=ProductShell.raw_model _ _ F). pose(s0:=ProductShell.old_model _ _ F).
 pose proof(m _ old)as raw0;rewrite model_rename in raw0. pose proof(m _ src)as six0;rewrite TypingViews.model_ren in six0.
 pose(rsize:=ArithmeticTermTowerBounds.increasing 512 J w).
 pose(size:=reflexive J w).
 pose(code:=Guards.code J (rn f V)(rn f H)(rn f W)(rn f R) (it 512 w) R0 w(H0 0)bb).
 pose(path:=Guards.signed J (rn f V)(rn f H)(rn f W)(rn f R) (it 512 w) R0 w(H0 0)bb).
 assert(cc:forall k a v,le G k b ->le G a b->derives G(er V H k a v)->
     derives J(er w(H0 0)(rn f k)(rn f a)(rn f v))).
 { intros k a v k0 a0 D. pose proof(m _ D)as c0;rewrite ErasureFunctionViews.erases_ren in c0.
   exact(code _ _ _ raw0 six0 r0 s0 rsize size(m _ k0)(m _ a0)c0). }
 assert(copy:forall k a b0 l r key,le G k b->le G a b->le G b0 b->le G key b->
  derives G(Evidence.rows V H key k a b0 l r key)->
  derives J(Evidence.rows w(H0 0)(rn f key)(rn f k)(rn f a)(rn f b0)(rn f l)(rn f r)(rn f key))).
 { intros k a b0 l r key k0 a0 b1 key0 D. pose(L0:=and_left _ _ _ D). pose(rest:=and_right _ _ _ D).
   pose proof(m _ (and_left _ _ _(and_right _ _ _ rest)))as eqn;rewrite fact_rename in eqn.
   apply and_intro;[exact(cc _ _ _ k0 a0 L0)|]. apply and_intro;[exact(cc _ _ _ k0 b1(and_left _ _ _ rest))|].
   apply and_intro;[exact(path _ _ _ _ raw0 six0 r0 s0 rsize size(m _ k0)(m _ key0)eqn)|apply reflexive]. }
 pose(n0:=transitive _ _ _ _ (successor_right G n n(reflexive _ _))depth).
 pose(PL:=cc _ _ _ n0(fields 4 ltac:(lia))lc).
 pose(PR:=cc _ _ _ n0(fields 5 ltac:(lia))rc).
 pose(D:=copy _ _ _ _ _ _ n0(fields 0 ltac:(lia))(fields 1 ltac:(lia))(fields 6 ltac:(lia))op).
 pose(B0:=copy _ _ _ _ _ _ depth(fields 2 ltac:(lia))(fields 3 ltac:(lia))(fields 7 ltac:(lia))body).
 cbn [nth] in PL,PR,D,B0. unfold X,Y in PL,PR|-*;rewrite !AgreementProductView.product_ren in PL,PR|-*.
 pose(out:=Church.at_codes _ w R0 H0 P K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F PL PR D B0).
 pose proof(m _ fee)as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 pose(limit:=fun k (small:k+290<=7100)=>transitive _ _ _ _ (StagePrices.advance J 290 7100 k bb small)paid).
 pose(rb:=limit StagePrices.raw ltac:(vm_compute;lia)). pose(sb:=limit StagePrices.result ltac:(vm_compute;lia)).
 exact(post J(p 7)P(p 15)(K 3)_ _ _ _ _ _ _ _ (ProductShell.receiving_raw _ _ F)
 (ProductShell.result_model _ _ F)raw0 six0(transitive _ _ _ _ rb(m _ rw))(transitive _ _ _ _ sb(m _ sw))sb out).
Qed.
End Paid.
Print Assumptions write.
