(** Allocate all projection scratch internally and return the four Code rows
    and two compact signed certificates in the actual receiving six table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From AgreementIntegration Require Import AgreementProductView AgreementProjectedRows AgreementRebase.
From ManuscriptUntaggedEquality Require OpeningModels.
From ManuscriptRoundPropagation Require Room.
From ManuscriptHitPricedProjection Require Transfer.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptUntaggedEquality Require StageAllocation StageModels.
Local Abbreviation Q:=Double.ceiling.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Section Projection.
Variables (G:list formula)(O S W F n a b c d A B C D L U e j h:term).
Context (old:derives G(model W F(Succ W)))(src:derives G(TypingProgram.model O F(Succ W)S))
 (ec:derives G(Le e(Q h)))(lp:derives G(Le(prod a b A B)(Q j)))(rp:derives G(Le(prod c d C D)(Q j)))
 (lo:derives G(erases O S n(prod a b A B)L))(hi:derives G(erases O S n(prod c d C D)U))(tree:derives G(signed O S n e L U)).
Theorem fields T R V H (raw:derives G(model T R(Succ T)))(six:derives G(TypingProgram.model V R(Succ T)H))
 (room:derives G(Le(it 374 (Transfer.seed n j h))T))(fund:derives G(Le(it 36 T)V)):
 derives G(Transfer.conclusion V H j h n a b c d A B C D).
Proof.
 eapply(OpeningModels.for_comparison G (Add O W));intros J f p q mv s w proj opening _.
 pose proof(mv _ old)as o;rewrite model_rename in o.
 pose proof(mv _ src)as old_six;rewrite model_ren in old_six.
 assert(copy:forall op xs,derives J(fact(rn f S)(Succ(rn f O))op xs)->derives J(fact(p 1)(Succ(p 0))op xs)).
 { intros op xs edge;eapply(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ o(original _ _ proj));[rewrite w;apply ArithmeticDigitBounds.extend_left|
 exact old_six|exact(source _ _ proj)|rewrite s;apply ArithmeticAdditionCancellation.extend_right|exact edge]. }
 rewrite Transfer.conclusion_ren.
 refine(Transfer.fields J p q (rn f n)(rn f a)(rn f b)(rn f c)(rn f d)(rn f A)(rn f B)(rn f C)(rn f D)
 (rn f L)(rn f U)(rn f e)(rn f j)(rn f h)(rn f T)(rn f R)(rn f V)(rn f H) proj opening _ _ _ _ (mv _ ec) _ _ _ _ _).
 - pose proof(mv _ raw)as r;rewrite model_rename in r;exact r.
 - pose proof(mv _ six)as k;rewrite model_ren in k;exact k.
 - pose proof(mv _ room)as x;cbn [rename_formula]in x;rewrite ArithmeticTermTowerBounds.iterate_rename in x;exact x.
 - pose proof(mv _ fund)as x;cbn [rename_formula]in x;rewrite ArithmeticTermTowerBounds.iterate_rename in x;exact x.
 - pose proof(mv _ lp)as x;cbn [rename_formula]in x;rewrite product_ren in x;exact x.
 - pose proof(mv _ rp)as x;cbn [rename_formula]in x;rewrite product_ren in x;exact x.
 - pose proof(mv _ lo)as x;rewrite erases_ren,product_ren in x;exact(copy _ _ x).
 - pose proof(mv _ hi)as x;rewrite erases_ren,product_ren in x;exact(copy _ _ x).
 - pose proof(mv _ tree)as x;rewrite signed_ren in x;exact(copy _ _ x).
Qed.
End Projection.
Section Allocation.
Variables (G:list formula)(O S W F n a b c d A B C D L U e j h:term).
Context (old:derives G(model W F(Succ W)))(src:derives G(TypingProgram.model O F(Succ W)S))
 (ec:derives G(Le e(Q h)))(lp:derives G(Le(prod a b A B)(Q j)))(rp:derives G(Le(prod c d C D)(Q j)))
 (lo:derives G(erases O S n(prod a b A B)L))(hi:derives G(erases O S n(prod c d C D)U))(tree:derives G(signed O S n e L U)).
Theorem construct Z
 (use:forall J f, moves G J f -> forall R H,
 let z:=rn f(Transfer.seed n j h) in
 derives J(model(it 374 z)R(Succ(it 374 z)))->
 derives J(TypingProgram.model(it 410 z)R(Succ(it 374 z))H)->
 derives J(Le R(Supply.price(it 374 z)))->derives J(Le H(Supply.price(it 410 z)))->
 derives J(Transfer.conclusion(it 410 z)H(rn f j)(rn f h)(rn f n)(rn f a)(rn f b)(rn f c)(rn f d)
 (rn f A)(rn f B)(rn f C)(rn f D))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(StageAllocation.open_at G (Transfer.seed n j h) 374 1(fun _=>410));intros J f mv R K group.
 pose(raw:=StageModels.raw_model _ _ _ _ _ _ group);pose(tables:=StageModels.members _ _ _ _ _ _ group 0 ltac:(lia)).
 apply(use J f mv R(K 0)raw(snd tables)(StageModels.raw_bound _ _ _ _ _ _ group)(fst tables)).
 (* Move the original hypotheses into the allocator's conservative extension. *)
 pose proof(mv _ old)as o;rewrite model_rename in o.
 pose proof(mv _ src)as s;rewrite model_ren in s.
 pose proof(mv _ lo)as l;pose proof(mv _ hi)as r;rewrite erases_ren,product_ren in l,r.
 pose proof(mv _ tree)as edge;rewrite signed_ren in edge.
 pose proof(mv _ lp)as x;pose proof(mv _ rp)as y;cbn [rename_formula] in x,y;rewrite product_ren in x,y.
 apply(fields J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o s (mv _ ec)x y l r edge _ _ _ _ raw(snd tables));apply reflexive.
Qed.
End Allocation.
Print Assumptions fields.
Print Assumptions construct.
