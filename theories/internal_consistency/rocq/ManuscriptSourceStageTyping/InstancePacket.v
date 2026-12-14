(** Instantiate the family carried by the projected packet. One selected
    operand is shared by both physical cuts. The new packet quantifies over
    independent sites of the two result classifiers. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceStageTyping Require Import InstanceFrame.
From ManuscriptSourceStageTyping Require ApplicationSites ScopedSorts.
From ManuscriptUntaggedEquality Require InstanceSites InstanceModels ErasedCut Family Sites StagePacket.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Ltac selected_row m H result :=
 pose proof(m _ H) as result; rewrite Sites.site_ren,InstanceFrame.site in result.

Lemma store (agree:ErasedCut.agrees) G e z n u s t x y V H W R
 v w h a j d (C:context G e z n u s t x y)
 (source:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (rw:derives G(Le W z))(sw:derives G(Le V z))
 (arg:derives G(Sites.site(sites e)n u v w))
 (left:derives G(Sites.site(sites e)(Succ n)s h a))(right:derives G(Sites.site(sites e)(Succ n)t j d))
 (body:derives G(Sites.answer V H V(Succ n)a d)):
 derives G(StagePacket.packet(sites e)(it 3752 z)n x y).
Proof.
 apply InstanceModels.packet;intros J f P N m group.
 rewrite InstanceFrame.family.
 destruct (transport _ _ _ _ _ _ _ _ _ _ _ m C) as [O T F Z U L M].
 pose proof(m _ source)as src;rewrite model_rename in src.
 pose proof(m _ old)as sx;rewrite TypingViews.model_ren in sx.
 selected_row m arg A. selected_row m left B. selected_row m right D.
 pose proof(m _ body)as E;rewrite Sites.answer_ren in E.
 exact(InstanceSites.result_family J (original_width(move f e))(original_table(move f e))(tags(move f e))
 (raw_width(move f e))(raw_table(move f e))(six_width(move f e))(six_table(move f e))
 (rn f z)P(rn f V)(rn f H)(rn f W)(rn f R)(rn f V)(rn f n)(rn f u)(rn f v)(rn f w)
 (rn f s)(rn f h)(rn f a)(rn f t)(rn f j)(rn f d)(rn f x)(rn f y)N
 agree O T src sx group F Z(m _ rw)(m _ sw)U L M A B D E).
Qed.

Lemma at_sites (agree:ErasedCut.agrees) G e z n u s t x y v w h a j d (C:context G e z n u s t x y)
 (packet:derives G(StagePacket.packet(sites e)z(Succ n)s t))
 (arg:derives G(Sites.site(sites e)n u v w))
 (left:derives G(Sites.site(sites e)(Succ n)s h a))(right:derives G(Sites.site(sites e)(Succ n)t j d)):
 derives G(StagePacket.packet(sites e)(it 3752 z)n x y).
Proof.
 eapply StagePacket.take;[exact packet|];intros J f m state bound rows.
 rewrite StagePacket.packet_ren,ArithmeticTermTowerBounds.iterate_rename,InstanceFrame.packet.
 selected_row m arg A. selected_row m left B. selected_row m right D.
 pose proof(and_right _ _ _(and_right _ _ _ rows))as F.
 change(derives J(Family.family(act f(sites e))(state 2)(state 3)(state 2)(Succ(rn f n))(rn f s)(rn f t)))in F.
 rewrite InstanceFrame.family in F.
 pose(path:=Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ F B D).
 eapply store;[exact agree|exact(transport _ _ _ _ _ _ _ _ _ _ _ m C)|exact(and_left _ _ _ rows)|
 exact(and_left _ _ _(and_right _ _ _ rows))|exact(bound 0 ltac:(lia))|exact(bound 2 ltac:(lia))|
 exact A|exact B|exact D|exact path].
Qed.

Theorem from_scopes (agree:ErasedCut.agrees) G e z n u s t x y (C:context G e z n u s t x y)
 (room:derives G(Le(Midpoint.fee(original_width e))(six_width e)))
 (left:derives G(raw e Scope[Succ n;s]))(right:derives G(raw e Scope[Succ n;t]))
 (packet:derives G(StagePacket.packet(sites e)z(Succ n)s t)):
 derives G(StagePacket.packet(sites e)(it 3752 z)n x y).
Proof.
 pose proof C as C0;destruct C0 as [O T F Z U L R].
 pose(choose:=fun depth subject => ScopedSorts.choose G (original_width e)(original_table e)(tags e)
  (raw_width e)(raw_table e)(six_width e)(six_table e)depth subject O T F room).
 eapply ApplicationSites.three;[exact(choose _ _ U)|exact(choose _ _ left)|exact(choose _ _ right)|].
 intros J f v w h a j d m A B D.
 change(derives J(Sites.site(act f(sites e))(rn f n)(rn f u)v w))in A.
 change(derives J(Sites.site(act f(sites e))(Succ(rn f n))(rn f s)h a))in B.
 change(derives J(Sites.site(act f(sites e))(Succ(rn f n))(rn f t)j d))in D.
 rewrite InstanceFrame.site in A,B,D.
 pose proof(m _ packet)as E;rewrite StagePacket.packet_ren,InstanceFrame.packet in E.
 rewrite StagePacket.packet_ren,ArithmeticTermTowerBounds.iterate_rename,InstanceFrame.packet.
 eapply at_sites;[exact agree|exact(transport _ _ _ _ _ _ _ _ _ _ _ m C)|exact E|exact A|exact B|exact D].
Qed.
Print Assumptions from_scopes.
