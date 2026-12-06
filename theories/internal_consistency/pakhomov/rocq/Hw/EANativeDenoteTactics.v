(** Compositional denotation of native EA templates. Atomic meaning and
    term witnesses are supplied explicitly by each mathematical family. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EANativeCodingSyntax EANativeEvalTactics.
Unset Implicit Arguments.

Lemma enc_lift_zero t : ren_term (fun i => 0+i) t = t.
Proof. apply ren_term_id. Qed.
Lemma enc_lift_succ k t :
  ren_term (fun i => S k+i) t = ren_term S (ren_term (fun i => k+i) t).
Proof. rewrite ren_term_comp. reflexivity. Qed.
Ltac enc_lift_eval A :=
  repeat rewrite enc_lift_succ; rewrite ?enc_lift_zero; enc_eval A.

Lemma enc_imp_denote M rho p q :
  er_formula_denote M rho (Imp p q) <->
  (er_formula_denote M rho p -> er_formula_denote M rho q).
Proof. reflexivity. Qed.
Lemma enc_not_denote M rho p :
  er_formula_denote M rho (Not p) <-> ~er_formula_denote M rho p.
Proof. reflexivity. Qed.

Lemma enc_exists_iff {X : Type} (P Q : X -> Prop) :
  (forall x, P x <-> Q x) -> ((exists x, P x) <-> exists x, Q x).
Proof. firstorder. Qed.
Lemma enc_forall_iff {X : Type} (P Q : X -> Prop) :
  (forall x, P x <-> Q x) -> ((forall x, P x) <-> forall x, Q x).
Proof. firstorder. Qed.
Lemma enc_imp_iff (P P' Q Q' : Prop) :
  (P <-> P') -> (Q <-> Q') -> ((P -> Q) <-> (P' -> Q')).
Proof. tauto. Qed.
Lemma enc_not_iff (P Q : Prop) : (P <-> Q) -> (~P <-> ~Q).
Proof. tauto. Qed.
Lemma enc_iff_iff (P P' Q Q' : Prop) :
  (P <-> P') -> (Q <-> Q') -> ((P <-> Q) <-> (P' <-> Q')).
Proof. tauto. Qed.
Lemma enc_or_iff (P P' Q Q' : Prop) :
  (P <-> P') -> (Q <-> Q') -> (P \/ Q <-> P' \/ Q').
Proof. tauto. Qed.
Lemma enc_and_iff (P P' Q Q' : Prop) :
  (P <-> P') -> (Q <-> Q') -> (P /\ Q <-> P' /\ Q').
Proof. tauto. Qed.

(** The recursion follows the displayed formula. The atom callback must
    close its goal; [term_tac] produces actual term-denotation witnesses.
    Bounded quantifiers and Iff are handled before their encodings unfold. *)
Ltac enc_denote M classic A term_tac atom :=
  first [ reflexivity | solve [atom] |
    lazymatch goal with
    | |- er_formula_denote _ _ (bounded_exists _ _) <-> _ =>
        erewrite (enc_bounded_exists_denote M classic A);
          [apply enc_exists_iff; intro; apply enc_and_iff;
            [reflexivity | enc_denote M classic A term_tac atom] | term_tac]
    | |- er_formula_denote _ _ (bounded_forall _ _) <-> _ =>
        erewrite (enc_bounded_forall_denote M A);
          [apply enc_forall_iff; intro; apply enc_imp_iff;
            [reflexivity | enc_denote M classic A term_tac atom] | term_tac]
    | |- er_formula_denote _ _ (Iff _ _) <-> _ =>
        rewrite (er_iff_denote M classic);
        apply enc_iff_iff;
        enc_denote M classic A term_tac atom
    | |- er_formula_denote _ _ (And _ _) <-> _ =>
        rewrite (er_and_denote M classic); apply enc_and_iff;
        enc_denote M classic A term_tac atom
    | |- er_formula_denote _ _ (Or _ _) <-> _ =>
        rewrite (er_or_denote M classic); apply enc_or_iff;
        enc_denote M classic A term_tac atom
    | |- er_formula_denote _ _ (Imp _ _) <-> _ =>
        rewrite enc_imp_denote; apply enc_imp_iff;
        enc_denote M classic A term_tac atom
    | |- er_formula_denote _ _ (Not _) <-> _ =>
        rewrite enc_not_denote; apply enc_not_iff;
        enc_denote M classic A term_tac atom
    end ].

Print Assumptions enc_exists_iff.
Print Assumptions enc_forall_iff.
Print Assumptions enc_imp_iff.
