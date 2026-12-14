(** Recover the same subject and mark on an earlier tagger when the
    earlier raw checker already holds this literal typing proof. *)
From Stdlib Require Import List.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptLookupFull Require Carry Rows.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation tag W H:=(SubjectTags.row(Storage.ceiling W)H).
Lemma local G W R L U K c d C s T z l
 (raw:derives G(model W R(Succ W)))(small:derives G(Rows.tags W L))(large:derives G(Rows.tags U K))
 (room:derives G(Le W U))(tree:derives G(fact R(Succ W)Tree[c;tj d C s T]))
 (known:derives G(tag U K c z l)):derives G(tag W L c z l).
Proof.
 pose(pkt:=TagInduction.typing _ _ _ _ _ _ _ _ _ raw small tree).
 eapply(TagPackets.open_packet _ _ _ _ _ pkt);intros J f m x marks [sel px pm].
 pose proof(m _ small)as sm;pose proof(m _ large)as lg;unfold Rows.tags in sm,lg;rewrite TagInductionRules.model_ren in sm,lg.
 pose(com:=Carry.ready _ _ _ _ _ _ _ _ (m _ room)sm lg(and_intro _ _ _ sel(and_intro _ _ _ px pm))).
 pose proof(m _ known)as old. unfold tag,SubjectTags.row in old|-*;rewrite fact_rename in old|-*;cbn [map rename_term]in old|-*;rewrite TagPackets.ceiling_ren in old|-*.
 pose(eq:=TaggerFunction.unique _ _ _ _ _ _ _ _ lg(and_left _ _ _ com)old).
 exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_left _ _ _ eq)(and_right _ _ _ eq)sel).
Qed.
Print Assumptions local.
