(** Recover the very same six proof and label row from independent donor
    tables. Only the seven visible typing fields determine the new width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticTermTowerBounds
 ArithmeticQuantifierBlocks ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticLeastModelSubstitution.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptCompactLabels Require Endpoint.
From ManuscriptCompactTyping Require Endpoint.
From ManuscriptCompactEntry Require Packet.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation paired:=CertificateLabels.paired.
Definition width z:=it 512 z.

Theorem at_receiver G z W R V H L K U P X T Y M n D E c s h A g
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(labs:derives G(CertificateLabels.model L K))
 (dst:derives G(model U P(Succ U)))(recv:derives G(TypingProgram.model X P(Succ U)T))(marks:derives G(CertificateLabels.model Y M))
 (old:derives G(paired L K V H n D E c s h A g))(fit:Install.fit G z[n;D;E;c;s;A;g])
 (ur:derives G(Le(width z)U))(xr:derives G(Le(width z)X))(yr:derives G(Le(it 30 z)Y)):
 derives G(paired Y M X T n D E c s h A g).
Proof.
 pose(F:=Install.at_field _ _ _ fit). apply and_intro.
 - exact(ManuscriptCompactTyping.Endpoint.copy G V H W R U P X T z n D E c s A g raw six dst recv ur xr
     (F 0)(F 1)(F 2)(F 3)(F 4)(F 5)(F 6)(and_left _ _ _ old)).
 - exact(ManuscriptCompactLabels.Endpoint.at_30 G L K Y M z c h labs marks(F 3)yr(and_right _ _ _ old)).
Qed.

Definition input W R V H L K n D E c s h A g:=
 And(model W R(Succ W))(And(TypingProgram.model V R(Succ W)H)
 (And(CertificateLabels.model L K)(paired L K V H n D E c s h A g))).
Lemma input_ren W R V H L K n D E c s h A g f:rename_formula f(input W R V H L K n D E c s h A g)=
 input(rn f W)(rn f R)(rn f V)(rn f H)(rn f L)(rn f K)(rn f n)(rn f D)(rn f E)
 (rn f c)(rn f s)(rn f h)(rn f A)(rn f g).
Proof.
 unfold input,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed;cbn [rename_formula].
 rewrite model_rename,TypingViews.model_ren,!fact_rename,(Supply.real_ren Supply.labels L Zero Zero K);reflexivity.
Qed.
Theorem construct G z W R V H L K n D E c s h A g
 (old:derives G(input W R V H L K n D E c s h A g))(fit:Install.fit G z[n;D;E;c;s;A;g]):
 derives G(Packet.result(width z)n D E c s h A g).
Proof.
 eapply(Packet.with_tables G(width z));intros J f moved P T M p t m dst recv marks.
 rewrite Packet.result_ren. apply(Packet.put _ _ _ _ _ _ _ _ _ _ _ _ _ p t m dst recv marks).
 pose proof(moved _ old)as O;rewrite input_ren in O.
 pose(F:=Install.at_field _ _ _ fit).
 eapply(at_receiver J(rn f z)(rn f W)(rn f R)(rn f V)(rn f H)(rn f L)(rn f K)).
 - exact(and_left _ _ _ O).
 - exact(and_left _ _ _(and_right _ _ _ O)).
 - exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ O))).
 - exact dst.
 - exact recv.
 - exact marks.
 - exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ O))).
 - repeat apply Conversion.cons_fit;first[exact(moved _ (F 0))|exact(moved _ (F 1))|exact(moved _ (F 2))|
    exact(moved _ (F 3))|exact(moved _ (F 4))|exact(moved _ (F 5))|exact(moved _ (F 6))|apply Conversion.nil_fit].
 - unfold width;rewrite ArithmeticTermTowerBounds.iterate_rename;apply reflexive.
 - unfold width;rewrite ArithmeticTermTowerBounds.iterate_rename;apply reflexive.
 - unfold width;rewrite ArithmeticTermTowerBounds.iterate_rename;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Definition row_width n D E c s A g:=width(tuple_term[n;D;E;c;s;A;g]).
Definition inference(e:env):=Imp(input(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)(e 12)(e 13))
 (Packet.result(row_width(e 6)(e 7)(e 8)(e 9)(e 10)(e 12)(e 13))(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)(e 12)(e 13)).
Definition sentence:=ArithmeticQuantifierBlocks.alls 14(inference Var).
Theorem universal:derives [] sentence.
Proof.
 do 14 apply all_intro;apply imp_intro.
 eapply construct;[apply here|].
 pose(F:=fun i=>ArithmeticCallBounds.field i [Var 6;Var 7;Var 8;Var 9;Var 10;Var 12;Var 13]).
 repeat apply Conversion.cons_fit;first[apply(F 0)|apply(F 1)|apply(F 2)|apply(F 3)|apply(F 4)|apply(F 5)|apply(F 6)|apply Conversion.nil_fit].
Qed.
Print Assumptions at_receiver.
Print Assumptions construct.
Print Assumptions universal.
