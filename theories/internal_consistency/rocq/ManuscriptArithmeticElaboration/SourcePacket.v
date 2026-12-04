(** Read the original code and its classifier proof in a common original checker.
    Both tagger results refer to those exact proof codes. *)
From SourceInduction Require Export PacketRows.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules TagPackets SubjectTags Storage.
From SourceInduction Require PacketRows OriginalPackets.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation U := (unary TSort).
Local Abbreviation raw W R c j := (fact R (Succ W) Tree [c;j]).

Lemma origin G q c j W R (saved:derives G (OriginalPackets.completed q c j))
 (room:derives G (Le q W)) (md:derives G (model W R (Succ W))):derives G (raw W R c j).
Proof.
 eapply (OriginalPackets.open_packet _ _ _ _ _ saved). intros J f act a fields content.
 rewrite fact_rename;cbn [map rn]. moved act md dest.
 eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact (fields 9 ltac:(lia))|exact (act _ room)]|
 exact (and_left _ _ _ (and_right _ _ _ content))|exact dest|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ content)))].
Qed.

Definition formation W R H c d D t A g p :=
 And (raw W R c (tj d D t A)) (And (raw W R p (tj d D A (U g)))
 (And (TagPackets.packet W H c) (TagPackets.packet W H p))).
Lemma formation_ren W R H c d D t A g p f:
 rename_formula f (formation W R H c d D t A g p)=
 formation (rn f W)(rn f R)(rn f H)(rn f c)(rn f d)(rn f D)(rn f t)(rn f A)(rn f g)(rn f p).
Proof. unfold formation;cbn [rename_formula];rewrite !fact_rename,!TagPackets.packet_ren;reflexivity. Qed.

Theorem parse G q c d D t A W R H Z (saved:derives G(OriginalPackets.completed q c (tj d D t A)))
 (room:derives G(Le q W))(md:derives G(model W R(Succ W)))
 (tags:derives G(SubjectTags.model (Storage.ceiling W) H))
 (use:forall J f,extends G J f->forall g p,
    derives J(formation (rn f W)(rn f R)(rn f H)(rn f c)(rn f d)(rn f D)(rn f t)(rn f A) g p)->
    derives J(rename_formula f Z)):derives G Z.
Proof.
 pose (src:=origin _ _ _ _ _ _ saved room md).
 pose (witnesses:=PacketRows.read false _ _ c d D t t A W R saved room md).
 eapply (PacketRows.with_rows _ _ _ _ _ _ _ _ _ witnesses). intros J f act g p x y rr.
 moved act md dest. moved act src parent.
 pose proof (act _ tags) as h;rewrite TagInductionRules.model_ren in h.
 pose (r:=and_right _ _ _ (and_right _ _ _ rr)).
 apply (use J f act g p). unfold formation;apply and_intro;[exact parent|apply and_intro;[exact r|]].
 apply and_intro; eapply TagInduction.typing;[exact dest|exact h|exact parent|exact dest|exact h|exact r].
Qed.

Print Assumptions origin.
Print Assumptions parse.
