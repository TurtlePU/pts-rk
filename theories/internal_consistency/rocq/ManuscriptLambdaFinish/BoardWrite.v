(** Install both rebased judgments and the final right-hand conversion in the
    same original-model and depth tables. The two rows keep their own keys. *)
From Stdlib Require Import List Lia.
From ManuscriptChangedDomain Require Finish Guards Plan.
From ManuscriptChangedBinders Require Typed Funding Window.
From ManuscriptMeasuredCongruence Require Board Bank.
From ManuscriptEqualityFamily Require Seed Walk.
From ManuscriptFormationGraph Require CutCollect CutState RuleGraph.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormationOperator Require Side.
From SourceInduction Require PacketSchedule.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation B:=Funding.source.
Local Abbreviation mid:=Funding.middle.
Definition fam v right:=Typed.inner v right(v 6)(U(v 11)).
Definition rhs (v:env):=Typed.inner v true(v 9)(v 6).
Definition lhs(v:env):=tj(v 0)(v 1)(lam(v 4)(v 8))(pi(v 4)(v 6)).
Record data G W R lo out S v p b h c:=Data {
 old:derives G(model W R(Succ W));raw:derives G(model(B lo)S(Succ(B lo)));
 guards:Guards.source G(B lo)S v;small:Workspace.small G v(B lo);
 source_room:le G W lo; cap:le G c lo; height:le G(Walk.height 4 h)c; domain_fee:le G p h; family_fee:le G b h;
 edge:derives G(row W R Tree[p;Typed.edge v]);body:derives G(row W R Tree[b;fam v false]);
 decl:derives G(Side.saved lo(Typed.declaration v false)p);decl':derives G(Side.saved lo(Typed.declaration v true)p);
 body':derives G(Side.saved(mid lo)(fam v true)h);term':derives G(Side.saved(mid lo)(rhs v)h);
 left:derives G(Side.saved out(lhs v)c)
}.
Theorem write G W R lo out S v p b h c e (D:data G W R lo out S v p b h c)
 (board:Board.world G e(mid lo)out):
 derives G(PacketSchedule.packet Classifier.joint out c(Finish.judgment false v)).
Proof.
 destruct D as [old raw gd sm inc C fee fp fb edge body A A' B' right lhs0].
 pose(big:=ArithmeticTermTowerBounds.increasing (512+2442+2442) G lo).
 pose(tab:=Board.tables board);pose(w:=Board.input _ _ _ _ board).
 pose(mcap:=transitive _ _ _ _ C big).
 pose(clock:=transitive _ _ _ _ mcap (Board.clock board)).
 pose(hc:=transitive _ _ _ _ (Walk.levels G 0 4 h ltac:(lia))fee).
 pose(t:=transitive _ _ _ _ hc clock).
 pose(tq:=transitive _ _ _ _ t(Seed.budget _ _ tab)).
 pose(wf:=transitive _ _ _ _ inc(transitive _ _ _ _ big(Board.loc board))).
 pose(src:=Board.raw _ _ _ _ board).
 pose(space:=transitive _ _ _ _ (Funding.field_room G lo)(Board.loc board)).
 pose(bg:=Typed.guards_copy G(B lo)S(e 5)(e 6)v raw src
  (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(B lo))
    (transitive _ _ _ _ (Funding.field_room G lo)(snd(fst w))))gd).
 pose(gr:=Guards.build G(e 5)(e 6)(B lo)v src bg sm(transitive _ _ _ _ (Funding.field_room G lo)(snd(fst w)))).
 exact(Finish.lambda board sm space gr clock fee lhs0
  (Seed.literal G W R e _ p h old tab wf edge fp t)
  (Bank.bring _ _ _ _ _ _ tab w fp tq(Side.grow _ _ _ _ _ _ big(reflexive _ _)A))
  (Bank.bring _ _ _ _ _ _ tab w fp tq(Side.grow _ _ _ _ _ _ big(reflexive _ _)A'))
  (Seed.literal G W R e _ b h old tab wf body fb t)
  (Bank.bring _ _ _ _ _ _ tab w(reflexive _ _)tq B')
  (Bank.bring _ _ _ _ _ _ tab w(reflexive _ _)tq right)).
Qed.

Lemma move G J f W R lo out S v p b h c (m:mv G J f)(D:data G W R lo out S v p b h c):
 data J(rn f W)(rn f R)(rn f lo)(rn f out)(rn f S)(act f v)(rn f p)(rn f b)(rn f h)(rn f c).
Proof.
 destruct D as [old raw gd sm inc C fee fp fb edge body A A' B' right lhs0].
 pose(newgd:=Typed.guards_move _ _ _ _ _ _ m gd);rewrite Funding.source_ren in newgd.
 refine(Data _ _ _ _ _ _ _ _ _ _ _ _ _ newgd _ (m _ inc)(m _ C)(m _ fee)(m _ fp)(m _ fb) _ _ _ _ _ _ _).
 { pose proof(m _ old)as w;now rewrite model_rename in w. }
 { pose proof(m _ raw)as w;now rewrite model_rename,Funding.source_ren in w. }
 { intro i;pose proof(m _ (sm i))as w;cbn [rename_formula]in w;now rewrite Funding.source_ren in w. }
 all:match goal with
 | |- derives _ (row _ _ Tree _) =>
  first[let v:=fresh in pose proof(m _ edge)as v;unfold Typed.edge in v;rewrite fact_rename in v;cbn [map]in v;
    rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename in v;exact v
  |let v:=fresh in pose proof(m _ body)as v;unfold fam,Typed.inner in v;rewrite fact_rename in v;cbn [map]in v;
    rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in v;exact v]
 | |- derives _ (Side.saved _ _ _) =>
  multimatch goal with H:derives _(Side.saved _ _ _) |- _ =>
   let z:=fresh in pose proof(m _ H)as z;unfold fam,rhs,lhs,Typed.declaration,Typed.inner in z;
   rewrite Side.moved in z;rewrite ?Funding.middle_ren,?ArithmeticTypedSourceTreeViews.tj_rename,
     ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename in z;exact z end
 end.
Qed.
Theorem install G W R lo out S v p b h c (D:data G W R lo out S v p b h c)
 (paid:le G(ArithmeticTermTowerBounds.iterate 8140 lo)out):
 derives G(PacketSchedule.packet Classifier.joint out c(Finish.judgment false v)).
Proof.
 eapply(Board.allocate _ _ _ _ (Funding.final G lo out paid));intros J f m e board.
 rewrite Funding.middle_ren in board.
 rewrite PacketSchedule.packet_ren;unfold Finish.judgment;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,!ArithmeticBinaryConstructors.binary_rename.
 exact(write _ _ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ _ _ _ _ _ m D)board).
Qed.
Print Assumptions install.
