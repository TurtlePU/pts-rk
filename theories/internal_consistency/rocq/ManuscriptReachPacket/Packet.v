(** Five witnesses at the scheduled bill, in the order raw table, typing
    table, label table, trace table, output proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptCompactHit Require Prepared.
From ManuscriptDeletionWalk Require Services.
From ManuscriptDeletionAllocation Require Tables.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachSetup Require Standalone Models.
From ManuscriptReachDeletion Require Contract.
From ManuscriptReachPacket Require Rows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation le G x y := (derives G (Le x y)).

Definition matrix (e : env) := Rows.contents (e 5) (fun i => e (6+i)) (e 0) (e 1) (e 2) (e 3) (e 4).
Lemma matrix_sub e f : subst_formula f (matrix e) = matrix (mapped (subst_term f) e).
Proof. unfold matrix; rewrite Rows.contents_sub; reflexivity. Qed.
Definition result mid (a : env) := locals 5 (Tables.bill mid) (matrix Var) [mid] a.
Lemma bounded_result mid a : bounded (result mid a).
Proof. exact (locals_bounded 5 (Tables.bill mid) (matrix Var) [mid] a
  (Rows.bounded_contents (Var 5) (fun i=>Var (6+i)) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4))). Qed.
Lemma bill_ren mid f : rn f (Tables.bill mid) = Tables.bill (rn f mid).
Proof. unfold Tables.bill, Supply.price, ArithmeticFiniteSetActions.capacity, Room.marks;
 cbn [rename_term]; rewrite ArithmeticTermTowerBounds.iterate_rename; reflexivity. Qed.
Lemma result_ren mid a f : rename_formula f (result mid a) = result (rn f mid) (act f a).
Proof. unfold result; rewrite locals_ren, bill_ren; reflexivity. Qed.
Lemma result_sub mid a sigma : subst_formula sigma (result mid a) =
 result (subst_term sigma mid) (mapped (subst_term sigma) a).
Proof. unfold result; rewrite locals_sub; unfold Tables.bill, Supply.price, ArithmeticFiniteSetActions.capacity, Room.marks;
 cbn [subst_term]; rewrite ArithmeticTermTowerBounds.iterate_subst; reflexivity. Qed.

Lemma introduce_key G mid a R H K T q
 (bounds : forall i, i<5 -> le G (fields [R;H;K;T;q] (fun _=>Zero) i) (Tables.bill mid))
 (rows : derives G (Rows.contents mid a R H K T q)) : derives G (result mid a).
Proof.
 apply (introduce G 5 (Tables.bill mid) (matrix Var) [mid] a (fields [R;H;K;T;q] (fun _=>Zero)) bounds).
 unfold call; rewrite matrix_sub; exact rows.
Qed.
Theorem use G mid a Z (packet : derives G (result mid a))
 (go : forall J f, ArithmeticSourceModelWitnesses.extends G J f -> forall R H K T q,
   le J R (Tables.bill (rn f mid)) -> le J H (Tables.bill (rn f mid)) ->
   le J K (Tables.bill (rn f mid)) -> le J T (Tables.bill (rn f mid)) ->
   le J q (Tables.bill (rn f mid)) -> derives J (Rows.contents (rn f mid) (act f a) R H K T q) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 apply (eliminate G 5 (Tables.bill mid) (matrix Var) [mid] a Z packet). intros J f m e bounds rows.
 unfold call in rows; rewrite matrix_sub in rows. rewrite bill_ren in bounds.
 exact (go J f m (e 0) (e 1) (e 2) (e 3) (e 4)
   (bounds 0 ltac:(lia)) (bounds 1 ltac:(lia)) (bounds 2 ltac:(lia))
   (bounds 3 ltac:(lia)) (bounds 4 ltac:(lia)) rows).
Qed.

Local Lemma exact_output J p a f q (dest : Standalone.destination p)
 (actual : derives J (Contract.proof (act f p) (act f a) q)) :
 derives J (Rows.output (rn f (p 30)) (act f a) (rn f (p 15)) (rn f (p 17)) (rn f (p 24)) q).
Proof.
 destruct dest as [rw sw lw payload credit trace]. unfold Contract.proof, mapped in actual.
 rewrite trace, sw, lw, payload in actual; exact actual.
Qed.

Theorem put G mid p a (tables : Prepared.bank G p (Tables.bill mid)) (at_mid : p 30=mid)
 (dest : Standalone.destination p) (recv : Models.receiver G p) (written : derives G (Contract.written p a))
 (subject : derives G (Layout.cut p (a 11) (a 6) (a 13)))
 (marks : derives G (Layout.cut p (a 12) (a 7) (a 14)))
 (family : derives G (Layout.cut p (a 11) (a 8) (a 15))) : derives G (result mid a).
Proof.
 subst mid. pose (fixed := Prepared.fixed _ _ _ tables).
 pose proof dest as widths; destruct widths as [raw_width six_width label_width payload credit_width trace_width].
 pose (prices := Prepared.paid _ _ _ tables).
 assert (store : derives G (Rows.bank (p 30) a (p 13) (p 15) (p 17) (p 24))).
 { unfold Rows.bank; rewrite <-raw_width, <-six_width, <-label_width.
   apply and_intro; [exact (Models.raw recv)|]. apply and_intro; [exact (Models.six recv)|].
   apply and_intro; [exact (Models.labels recv)|]. apply and_intro.
   - rewrite <-trace_width; exact (Services.receiver _ p 3 _ eq_refl fixed).
   - exact (and_intro _ _ _ subject (and_intro _ _ _ marks family)). }
 assert (room : le G (p 14) (Tables.bill (p 30))).
 { rewrite six_width; eapply transitive;
   [exact (ArithmeticTermTowerBounds.height_monotone 1536 1792 ltac:(lia) G (p 30))|
    apply Prepared.width_price]. }
 eapply ex_elim; [exact written|].
 match goal with |-derives (?A :: ?L) _ => pose (m := ArithmeticSourceModelWitnesses.under_binder G A);
    pose (key := and_left _ _ _ (here L A)); pose (out := and_right _ _ _ (here L A)) end.
 unfold shift_formula; rewrite result_ren.
 apply (introduce_key _ _ _ (rn S (p 13)) (rn S (p 15)) (rn S (p 17)) (rn S (p 24)) (Var 0)).
 - rewrite <-bill_ren; intros [|[|[|[|[|i]]]]] valid; try lia; cbn [fields].
   + exact (m _ (prices 13 ltac:(cbn;tauto))).
   + exact (m _ (prices 15 ltac:(cbn;tauto))).
   + exact (m _ (prices 17 ltac:(cbn;tauto))).
   + exact (m _ (prices 24 ltac:(cbn;tauto))).
   + exact (transitive _ _ _ _ key (m _ room)).
 - apply and_intro.
   + pose proof (m _ store) as moved; rewrite Rows.bank_ren in moved; exact moved.
   + apply and_intro.
     * match goal with |- derives ?J _ => change (le J (Var 0) (rn S (Room.six (p 30)))) end.
       rewrite <-six_width; exact key.
     * exact (exact_output _ p a S (Var 0) dest out).
Qed.
Print Assumptions put.
Print Assumptions use.
