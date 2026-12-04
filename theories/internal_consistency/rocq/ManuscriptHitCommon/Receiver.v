(** Include rows from independently allocated original and six-rule checkers
    into a common raw, six and label model. Only their widths enter the fee. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptReachSetup Require Models.
From ManuscriptCompactEntry Require Packet.
From AgreementIntegration Require AgreementRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition worlds G W R H K := Models.models G W R W H W K.
Record covers G W V L z : Type := {
 raw_width:le G W z; typing_width:le G V z; label_width:le G L z
}.
Arguments raw_width {_ _ _ _ _}.
Arguments typing_width {_ _ _ _ _}.
Arguments label_width {_ _ _ _ _}.

Definition seed W V L := Add(Add V W)L.
Lemma source G W V L: covers G W V L(seed W V L).
Proof.
 pose(left:=ArithmeticAdditionCancellation.extend_right G(Add V W)L).
 constructor;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact left]|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact left]|
 apply ArithmeticDigitBounds.extend_left].
Qed.
Definition larger G W V L a b (s:covers G W V L a)(h:le G a b):covers G W V L b :=
 Build_covers _ _ _ _ _ (transitive _ _ _ _ (raw_width s)h)(transitive _ _ _ _ (typing_width s)h)
 (transitive _ _ _ _ (label_width s)h).
Definition same G a b (s:le G a b):covers G a a a b:=Build_covers _ _ _ _ _ s s s.
Definition move G J f W V L z (m:ArithmeticSourceModelWitnesses.extends G J f)(s:covers G W V L z)
 : covers J(rn f W)(rn f V)(rn f L)(rn f z):=
 Build_covers _ _ _ _ _ (m _ (raw_width s))(m _ (typing_width s))(m _ (label_width s)).

Definition raw_row G W R V H L K U P S N op xs (a:Models.models G W R V H L K)
 (b:worlds G U P S N)(inc:covers G W V L U)(row:derives G(fact R(Succ W)op xs)):derives G(fact P(Succ U)op xs) :=
 ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs(raw_width inc)(Models.raw a)(Models.raw b)row.
Definition six_row G W R V H L K U P S N op xs (a:Models.models G W R V H L K)
 (b:worlds G U P S N)(inc:covers G W V L U)(row:derives G(fact H(Succ V)op xs)):derives G(fact S(Succ U)op xs) :=
 AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (Models.raw a)(Models.raw b)(raw_width inc)
   (Models.six a)(Models.six b)(typing_width inc)row.
Definition pair G W R V H L K U P S N n D E c s h T g (a:Models.models G W R V H L K)
 (b:worlds G U P S N)(inc:covers G W V L U)(row:derives G(CertificateLabels.paired L K V H n D E c s h T g)):
 derives G(CertificateLabels.paired U N U S n D E c s h T g):=
 Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (fields[n;D;E;c;s;h;T;g](fun _=>Zero))
 a b(raw_width inc)(typing_width inc)(label_width inc)row.
Lemma allocate G U Z
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall P H K,
 le J P(Supply.price(rn f U))->le J H(Supply.price(rn f U))->le J K(Supply.price(rn f U))->
 worlds J(rn f U)P H K->derives J(rename_formula f Z)):derives G Z.
Proof.
 apply(Packet.with_tables G U Z);intros J f m P H K rp hp kp raw six lab.
 exact(use J f m P H K rp hp kp (Models.Build_models _ _ _ _ _ _ _ raw six lab)).
Qed.
