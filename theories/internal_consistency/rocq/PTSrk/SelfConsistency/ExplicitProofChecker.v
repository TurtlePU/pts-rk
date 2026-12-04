(** A total checker for arbitrary raw full-PTSe proof trees. Each node has
    an explicit conclusion, rule instance and complete premise list. The
    recursion budget is raw tree size, independently of acceptance.
    Soundness and coverage concern every source derivation, not examples. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.SelfConsistency Require Import StructuralCodes FiniteCodeFragments
  ExplicitJudgments ExplicitRuleCodes NativeProofCodes CertificateAdequacy.
Import ListNotations.

Module ExplicitProofChecker.
Import NativeProofCodes.NativeProofCodes.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes.

Definition code_eqb a b := if code_eq_dec a b then true else false.
Lemma code_eqb_true a b : code_eqb a b = true <-> a = b.
Proof. unfold code_eqb; destruct (code_eq_dec a b); intuition congruence. Qed.
Lemma code_eqb_refl a : code_eqb a a = true.
Proof. apply code_eqb_true; reflexivity. Qed.

Definition claim c := match c with Pair j _ => j | _ => Atom Input end.
Definition node r ps := Pair (encode_judgment (conclusion r))
  (Pair (encode_instance r) (encode_list ps)).

Fixpoint check_children (rec : code -> bool) (js : list judgment) (ps : list code) : bool :=
  match js,ps with
  | [],[] => true
  | j :: js,p :: ps => code_eqb (claim p) (encode_judgment j) && rec p &&
      check_children rec js ps
  | _,_ => false
  end.

Fixpoint check_tree (fuel : nat) (c : code) : bool :=
  match fuel,c with
  | S k,Pair j (Pair r ps) =>
      match decode_instance r,decode_list ps with
      | Some r,Some ps => code_eqb j (encode_judgment (conclusion r)) &&
          check_children (check_tree k) (premises r) ps
      | _,_ => false
      end
  | _,_ => false
  end.
Definition check c := check_tree (code_size c) c.

Lemma children_spec rec js ps : check_children rec js ps = true <->
  Forall2 (fun j p => claim p = encode_judgment j /\ rec p = true) js ps.
Proof.
  revert ps; induction js; intros [|p ps]; cbn [check_children].
  - split; intro H; constructor.
  - split; [discriminate | intro H; inversion H].
  - split; [discriminate | intro H; inversion H].
  - rewrite !andb_true_iff, code_eqb_true, IHjs.
    split; [intros [[HC HP] HT]; constructor; auto | intro H; inversion H; auto].
Qed.

Definition raw_provable c := exists j, encode_judgment j = c /\ provable j.
Lemma raw_encoded j : raw_provable (encode_judgment j) <-> provable j.
Proof.
  split.
  - intros [k [E H]]; apply judgment_injective in E; now subst.
  - intro H; exists j; auto.
Qed.

Theorem check_tree_sound fuel : forall c, check_tree fuel c = true -> raw_provable (claim c).
Proof.
  induction fuel; intros [tag|j [tag|r ps]] H; try discriminate.
  cbn [check_tree] in H.
  destruct (decode_instance r) as [ri|] eqn:ER; [|discriminate].
  destruct (decode_list ps) as [children|] eqn:EP; [|discriminate].
  apply andb_true_iff in H as [E HC]; apply code_eqb_true in E.
  apply children_spec in HC.
  assert (HP : Forall provable (premises ri)).
  { clear EP; induction HC as [|q p qs rest [EQ HT] HREST IH].
    - constructor.
    - constructor; [|exact IH]. apply raw_encoded.
      rewrite <- EQ; apply IHfuel; exact HT. }
  exists (conclusion ri); cbn [claim]; split; [symmetry; exact E |].
  apply instance_sound; exact HP.
Qed.
Theorem check_sound c : check c = true -> raw_provable (claim c).
Proof. apply check_tree_sound. Qed.

Lemma check_node fuel r ps : check_tree (S fuel) (node r ps) =
  check_children (check_tree fuel) (premises r) ps.
Proof.
  unfold node; cbn [check_tree]; rewrite instance_roundtrip, list_roundtrip,
    code_eqb_refl; reflexivity.
Qed.
Lemma member_size p ps : In p ps -> code_size p < code_size (encode_list ps).
Proof.
  induction ps; cbn [In encode_list code_size]; [tauto |].
  intros [<-|H]; [lia | specialize (IHps H); lia].
Qed.
Lemma child_size r ps p : In p ps -> code_size p < code_size (node r ps).
Proof. intro H; pose proof (member_size p ps H); unfold node; cbn [code_size]; lia. Qed.

Definition quotes j c := claim c = encode_judgment j /\
  forall fuel, code_size c <= fuel -> check_tree fuel c = true.

Theorem node_complete r ps : Forall2 quotes (premises r) ps -> quotes (conclusion r) (node r ps).
Proof.
  intro H; split; [reflexivity |].
  intros [|fuel] HB; [unfold node in HB; cbn [code_size] in HB; lia |].
  rewrite check_node; apply children_spec.
  assert (HS : forall p, In p ps -> code_size p <= fuel).
  { intros p HP; pose proof (child_size r ps p HP); lia. }
  clear HB; induction H as [|j p js ps [HC HV] HH IH]; constructor.
  - split; [exact HC | apply HV, HS; now left].
  - apply IH; intros q Hq; apply HS; now right.
Qed.

Fixpoint quote_context {n G} (d : @wf n G) : code :=
  match d with
  | wf_empty => node REmpty []
  | wf_extend G A a p => node (RExtend G A a) [quote_typing p]
  end
with quote_typing {n G t A} (d : @typ n G t A) : code :=
  match d with
  | typ_sort G i p => node (RSort G i) [quote_context p]
  | typ_variable G i p => node (RVariable G i) [quote_context p]
  | typ_product G A B a b p q => node (RProduct G A B a b) [quote_typing p;quote_typing q]
  | typ_lambda G A B t a b p q s => node (RLambda G A B t a b)
      [quote_typing p;quote_typing q;quote_typing s]
  | typ_application G A B f u p q => node (RApplication G A B f u) [quote_typing p;quote_typing q]
  | typ_conversion G t A B a p q => node (RConversion G t A B a) [quote_typing p;quote_equality q]
  end
with quote_equality {n G t u A} (d : @equal n G t u A) : code :=
  match d with
  | equal_reflexive G t A p => node (RReflexivity G t A) [quote_typing p]
  | equal_symmetric G t u A p => node (RSymmetry G t u A) [quote_equality p]
  | equal_transitive G t u v A p q => node (RTransitivity G t u v A) [quote_equality p;quote_equality q]
  | equal_beta G A B t u a b p q s v => node (RBeta G A B t u a b)
      [quote_typing p;quote_typing q;quote_typing s;quote_typing v]
  | equal_product G A A' B B' a b p q => node (RProductEquality G A A' B B' a b)
      [quote_equality p;quote_equality q]
  | equal_lambda G A A' B t t' a b p q s => node (RLambdaEquality G A A' B t t' a b)
      [quote_equality p;quote_equality q;quote_typing s]
  | equal_application G A B f f' u u' p q => node (RApplicationEquality G A B f f' u u')
      [quote_equality p;quote_equality q]
  | equal_conversion G t u A B a p q => node (REqualityConversion G t u A B a)
      [quote_equality p;quote_equality q]
  end.

Theorem quotation_complete :
  (forall n G (d : @wf n G), quotes (ContextJudgment G) (quote_context d)) /\
  (forall n G t A (d : @typ n G t A), quotes (TypingJudgment G t A) (quote_typing d)) /\
  (forall n G t u A (d : @equal n G t u A), quotes (EqualityJudgment G t u A) (quote_equality d)).
Proof.
  apply certificate_induction; intros;
    cbn [quote_context quote_typing quote_equality]; apply node_complete;
    cbn [premises]; repeat first [assumption | constructor].
Qed.

Theorem typing_quotation_checked n G t A (d : @typ n G t A) :
  claim (quote_typing d) = encode_judgment (TypingJudgment G t A) /\ check (quote_typing d) = true.
Proof.
  destruct (proj1 (proj2 quotation_complete) n G t A d) as [HC HV].
  split; [exact HC | apply HV; reflexivity].
Qed.

Theorem checker_adequacy j : provable j <->
  exists c, claim c = encode_judgment j /\ check c = true.
Proof.
  split.
  - destruct j; intro H; destruct H as [d].
    + exists (quote_context d).
      destruct (proj1 quotation_complete _ _ d) as [HC HV]; split; [exact HC | apply HV; reflexivity].
    + exists (quote_typing d); apply typing_quotation_checked.
    + exists (quote_equality d).
      destruct (proj2 (proj2 quotation_complete) _ _ _ _ _ d) as [HC HV]; split; [exact HC | apply HV; reflexivity].
  - intros [c [HC HT]]; apply raw_encoded; rewrite <- HC; apply check_sound; exact HT.
Qed.

Definition bottom_claim c : bool :=
  match decode_judgment (claim c) with
  | Some (@TypingJudgment 0 G t A) => term_eqb A NativeProofCodes.NativeProofCodes.Bottom
  | _ => false
  end.
Definition accepts_bottom c := check c && bottom_claim c.

Theorem bottom_sound c : accepts_bottom c = true ->
  exists t, @Typing.typ nat RankSorts 0 ε t NativeProofCodes.NativeProofCodes.Bottom.
Proof.
  unfold accepts_bottom; rewrite andb_true_iff; intros [HC HB].
  destruct (check_sound c HC) as [j [E HJ]].
  unfold bottom_claim in HB; rewrite <- E, judgment_roundtrip in HB.
  destruct j as [n G|n G t A|n G t u A]; try discriminate.
  destruct n; [|discriminate]; dependent elimination G.
  apply term_eqb_correct in HB; subst A; destruct HJ as [HT].
  exists t; apply typing_original; exact HT.
Qed.

Theorem bottom_complete t (d : typ ε t NativeProofCodes.NativeProofCodes.Bottom) :
  accepts_bottom (quote_typing d) = true.
Proof.
  destruct (typing_quotation_checked _ _ _ _ d) as [HC HT].
  unfold accepts_bottom, bottom_claim; rewrite HT, HC, judgment_roundtrip.
  reflexivity.
Qed.

Theorem atom_rejected t : check (Atom t) = false.
Proof. reflexivity. Qed.
Theorem unknown_rule_rejected j r ps : decode_instance r = None ->
  check (Pair j (Pair r ps)) = false.
Proof. intro H; unfold check; cbn [code_size check_tree]; now rewrite H. Qed.

End ExplicitProofChecker.
Print Assumptions ExplicitProofChecker.check_sound.
Print Assumptions ExplicitProofChecker.quotation_complete.
Print Assumptions ExplicitProofChecker.checker_adequacy.
Print Assumptions ExplicitProofChecker.bottom_sound.
Print Assumptions ExplicitProofChecker.bottom_complete.
Print Assumptions ExplicitProofChecker.unknown_rule_rejected.
