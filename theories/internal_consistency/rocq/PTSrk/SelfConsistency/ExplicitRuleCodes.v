(** Independent finite rule instances for the full explicit-equality source.
    Every instance records its scope, literal context, terms and ranks.
    No original-typing proof or successful normalization is a data field. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes
  ExplicitJudgments.
Import ListNotations.

Module ExplicitRuleCodes.
Import ContextLookupCodes.ContextLookupCodes ExplicitJudgments.ExplicitJudgments.

Inductive judgment : Type :=
| ContextJudgment {n} : Ctx nat n -> judgment
| TypingJudgment {n} : Ctx nat n -> Term nat n -> Term nat n -> judgment
| EqualityJudgment {n} : Ctx nat n -> Term nat n -> Term nat n -> Term nat n -> judgment.

Definition provable (j : judgment) : Prop :=
  match j with
  | ContextJudgment G => inhabited (wf G)
  | TypingJudgment G t A => inhabited (typ G t A)
  | EqualityJudgment G t u A => inhabited (equal G t u A)
  end.

Definition encode_judgment (j : judgment) : code :=
  match j with
  | @ContextJudgment n G => Pair (Atom GEmpty) (Pair (encode_nat n) (encode_ctx G))
  | @TypingJudgment n G t A => Pair (Atom CVar)
      (Pair (encode_nat n) (Pair (encode_ctx G) (Pair (encode_term t) (encode_term A))))
  | @EqualityJudgment n G t u A => Pair (Atom ERefl)
      (Pair (encode_nat n) (Pair (encode_ctx G)
        (Pair (encode_term t) (Pair (encode_term u) (encode_term A)))))
  end.

Definition decode_judgment (c : code) : option judgment :=
  match c with
  | Pair (Atom GEmpty) (Pair n G) =>
      n <- decode_nat n ;; G <- decode_ctx G n ;; Some (ContextJudgment G)
  | Pair (Atom CVar) (Pair n (Pair G (Pair t A))) =>
      n <- decode_nat n ;; G <- decode_ctx G n ;;
      t <- decode_term t n ;; A <- decode_term A n ;; Some (TypingJudgment G t A)
  | Pair (Atom ERefl) (Pair n (Pair G (Pair t (Pair u A)))) =>
      n <- decode_nat n ;; G <- decode_ctx G n ;; t <- decode_term t n ;;
      u <- decode_term u n ;; A <- decode_term A n ;; Some (EqualityJudgment G t u A)
  | _ => None
  end.

Theorem judgment_roundtrip j : decode_judgment (encode_judgment j) = Some j.
Proof.
  destruct j; cbn [encode_judgment decode_judgment]; rewrite nat_roundtrip;
    cbn [bind]; rewrite ctx_roundtrip; cbn [bind];
    repeat (rewrite term_roundtrip; cbn [bind]); reflexivity.
Qed.
Theorem judgment_injective j k : encode_judgment j = encode_judgment k -> j = k.
Proof.
  intro E; pose proof (judgment_roundtrip j) as H.
  rewrite E, judgment_roundtrip in H; congruence.
Qed.

Inductive instance : Type :=
| REmpty
| RExtend {n} (G : Ctx nat n) (A : Term nat n) (a : nat)
| RSort {n} (G : Ctx nat n) (i : nat)
| RVariable {n} (G : Ctx nat n) (i : Fin n)
| RProduct {n} (G : Ctx nat n) (A : Term nat n) (B : Term nat (S n)) (a b : nat)
| RLambda {n} (G : Ctx nat n) (A : Term nat n) (B t : Term nat (S n)) (a b : nat)
| RApplication {n} (G : Ctx nat n) (A : Term nat n) (B : Term nat (S n)) (f u : Term nat n)
| RConversion {n} (G : Ctx nat n) (t A B : Term nat n) (a : nat)
| RReflexivity {n} (G : Ctx nat n) (t A : Term nat n)
| RSymmetry {n} (G : Ctx nat n) (t u A : Term nat n)
| RTransitivity {n} (G : Ctx nat n) (t u v A : Term nat n)
| RBeta {n} (G : Ctx nat n) (A : Term nat n) (B t : Term nat (S n)) (u : Term nat n) (a b : nat)
| RProductEquality {n} (G : Ctx nat n) (A A' : Term nat n) (B B' : Term nat (S n)) (a b : nat)
| RLambdaEquality {n} (G : Ctx nat n) (A A' : Term nat n) (B t t' : Term nat (S n)) (a b : nat)
| RApplicationEquality {n} (G : Ctx nat n) (A : Term nat n) (B : Term nat (S n)) (f f' u u' : Term nat n)
| REqualityConversion {n} (G : Ctx nat n) (t u A B : Term nat n) (a : nat).

Definition conclusion r : judgment :=
  match r with
  | REmpty => ContextJudgment ε
  | RExtend G A a => ContextJudgment (G & A)
  | RSort G i => TypingJudgment G (𝓤 i) (𝓤 0)
  | RVariable G i => TypingJudgment G (var i) (G !! i)
  | RProduct G A B a b => TypingJudgment G (Π A B) (𝓤 (Nat.max (S a) b))
  | RLambda G A B t a b => TypingJudgment G (lam A t) (Π A B)
  | RApplication G A B f u => TypingJudgment G (app f u) (subst B u)
  | RConversion G t A B a => TypingJudgment G t B
  | RReflexivity G t A => EqualityJudgment G t t A
  | RSymmetry G t u A => EqualityJudgment G u t A
  | RTransitivity G t u v A => EqualityJudgment G t v A
  | RBeta G A B t u a b => EqualityJudgment G (app (lam A t) u) (subst t u) (subst B u)
  | RProductEquality G A A' B B' a b =>
      EqualityJudgment G (Π A B) (Π A' B') (𝓤 (Nat.max (S a) b))
  | RLambdaEquality G A A' B t t' a b =>
      EqualityJudgment G (lam A t) (lam A' t') (Π A B)
  | RApplicationEquality G A B f f' u u' => EqualityJudgment G (app f u) (app f' u') (subst B u)
  | REqualityConversion G t u A B a => EqualityJudgment G t u B
  end.

Definition premises r : list judgment :=
  match r with
  | REmpty => []
  | RExtend G A a => [TypingJudgment G A (𝓤 a)]
  | RSort G i => [ContextJudgment G]
  | RVariable G i => [ContextJudgment G]
  | RProduct G A B a b => [TypingJudgment G A (𝓤 a); TypingJudgment (G & A) B (𝓤 b)]
  | RLambda G A B t a b => [TypingJudgment G A (𝓤 a);
      TypingJudgment (G & A) B (𝓤 b); TypingJudgment (G & A) t B]
  | RApplication G A B f u => [TypingJudgment G f (Π A B); TypingJudgment G u A]
  | RConversion G t A B a => [TypingJudgment G t A; EqualityJudgment G A B (𝓤 a)]
  | RReflexivity G t A => [TypingJudgment G t A]
  | RSymmetry G t u A => [EqualityJudgment G t u A]
  | RTransitivity G t u v A => [EqualityJudgment G t u A; EqualityJudgment G u v A]
  | RBeta G A B t u a b => [TypingJudgment G A (𝓤 a);
      TypingJudgment (G & A) B (𝓤 b); TypingJudgment (G & A) t B; TypingJudgment G u A]
  | RProductEquality G A A' B B' a b =>
      [EqualityJudgment G A A' (𝓤 a); EqualityJudgment (G & A) B B' (𝓤 b)]
  | RLambdaEquality G A A' B t t' a b =>
      [EqualityJudgment G A A' (𝓤 a); EqualityJudgment (G & A) t t' B;
       TypingJudgment (G & A) B (𝓤 b)]
  | RApplicationEquality G A B f f' u u' =>
      [EqualityJudgment G f f' (Π A B); EqualityJudgment G u u' A]
  | REqualityConversion G t u A B a =>
      [EqualityJudgment G t u A; EqualityJudgment G A B (𝓤 a)]
  end.

Theorem instance_sound r : Forall provable (premises r) -> provable (conclusion r).
Proof.
  destruct r; cbn [premises conclusion]; intro H;
    repeat match goal with
    | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
    end;
    cbn [provable] in *;
    repeat match goal with H : inhabited _ |- _ => destruct H end;
    constructor; eauto using wf_empty, wf_extend, typ_sort, typ_variable,
      typ_product, typ_lambda, typ_application, typ_conversion,
      equal_reflexive, equal_symmetric, equal_transitive, equal_beta,
      equal_product, equal_lambda, equal_application, equal_conversion.
Qed.

Fixpoint encode_list (xs : list code) : code :=
  match xs with [] => Atom GEmpty | x :: xs => Pair x (encode_list xs) end.
Fixpoint decode_list (c : code) : option (list code) :=
  match c with
  | Atom GEmpty => Some []
  | Pair x xs => xs <- decode_list xs ;; Some (x :: xs)
  | _ => None
  end.
Theorem list_roundtrip xs : decode_list (encode_list xs) = Some xs.
Proof. induction xs; cbn [encode_list decode_list]; try rewrite IHxs; reflexivity. Qed.

Definition fields n (G : Ctx nat n) (xs : list code) := encode_nat n :: encode_ctx G :: xs.
Definition encode_instance r : code :=
  let '(k,xs) :=
  match r with
  | REmpty => (0,[])
  | @RExtend n G A a => (1,fields n G [encode_term A;encode_nat a])
  | @RSort n G i => (2,fields n G [encode_nat i])
  | @RVariable n G i => (3,fields n G [encode_nat (fin_number i)])
  | @RProduct n G A B a b => (4,fields n G [encode_term A;encode_term B;encode_nat a;encode_nat b])
  | @RLambda n G A B t a b => (5,fields n G [encode_term A;encode_term B;encode_term t;encode_nat a;encode_nat b])
  | @RApplication n G A B f u => (6,fields n G [encode_term A;encode_term B;encode_term f;encode_term u])
  | @RConversion n G t A B a => (7,fields n G [encode_term t;encode_term A;encode_term B;encode_nat a])
  | @RReflexivity n G t A => (8,fields n G [encode_term t;encode_term A])
  | @RSymmetry n G t u A => (9,fields n G [encode_term t;encode_term u;encode_term A])
  | @RTransitivity n G t u v A => (10,fields n G [encode_term t;encode_term u;encode_term v;encode_term A])
  | @RBeta n G A B t u a b => (11,fields n G [encode_term A;encode_term B;encode_term t;encode_term u;encode_nat a;encode_nat b])
  | @RProductEquality n G A A' B B' a b => (12,fields n G [encode_term A;encode_term A';encode_term B;encode_term B';encode_nat a;encode_nat b])
  | @RLambdaEquality n G A A' B t t' a b => (13,fields n G [encode_term A;encode_term A';encode_term B;encode_term t;encode_term t';encode_nat a;encode_nat b])
  | @RApplicationEquality n G A B f f' u u' => (14,fields n G [encode_term A;encode_term B;encode_term f;encode_term f';encode_term u;encode_term u'])
  | @REqualityConversion n G t u A B a => (15,fields n G [encode_term t;encode_term u;encode_term A;encode_term B;encode_nat a])
  end in Pair (encode_nat k) (encode_list xs).

Definition decode_fields (k : nat) (xs : list code) : option instance :=
  match k,xs with
  | 0,[] => Some REmpty
  | 1,[n;G;A;a] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      A <- decode_term A n ;; a <- decode_nat a ;; Some (RExtend G A a)
  | 2,[n;G;i] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      i <- decode_nat i ;; Some (RSort G i)
  | 3,[n;G;i] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      i <- decode_nat i ;; i <- decode_fin n i ;; Some (RVariable G i)
  | 4,[n;G;A;B;a;b] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      A <- decode_term A n ;; B <- decode_term B (S n) ;;
      a <- decode_nat a ;; b <- decode_nat b ;; Some (RProduct G A B a b)
  | 5,[n;G;A;B;t;a;b] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      A <- decode_term A n ;; B <- decode_term B (S n) ;; t <- decode_term t (S n) ;;
      a <- decode_nat a ;; b <- decode_nat b ;; Some (RLambda G A B t a b)
  | 6,[n;G;A;B;f;u] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      A <- decode_term A n ;; B <- decode_term B (S n) ;; f <- decode_term f n ;;
      u <- decode_term u n ;; Some (RApplication G A B f u)
  | 7,[n;G;t;A;B;a] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      t <- decode_term t n ;; A <- decode_term A n ;; B <- decode_term B n ;;
      a <- decode_nat a ;; Some (RConversion G t A B a)
  | 8,[n;G;t;A] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      t <- decode_term t n ;; A <- decode_term A n ;; Some (RReflexivity G t A)
  | 9,[n;G;t;u;A] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      t <- decode_term t n ;; u <- decode_term u n ;; A <- decode_term A n ;;
      Some (RSymmetry G t u A)
  | 10,[n;G;t;u;v;A] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      t <- decode_term t n ;; u <- decode_term u n ;; v <- decode_term v n ;;
      A <- decode_term A n ;; Some (RTransitivity G t u v A)
  | 11,[n;G;A;B;t;u;a;b] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      A <- decode_term A n ;; B <- decode_term B (S n) ;; t <- decode_term t (S n) ;;
      u <- decode_term u n ;; a <- decode_nat a ;; b <- decode_nat b ;;
      Some (RBeta G A B t u a b)
  | 12,[n;G;A;A';B;B';a;b] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      A <- decode_term A n ;; A' <- decode_term A' n ;;
      B <- decode_term B (S n) ;; B' <- decode_term B' (S n) ;;
      a <- decode_nat a ;; b <- decode_nat b ;; Some (RProductEquality G A A' B B' a b)
  | 13,[n;G;A;A';B;t;t';a;b] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      A <- decode_term A n ;; A' <- decode_term A' n ;; B <- decode_term B (S n) ;;
      t <- decode_term t (S n) ;; t' <- decode_term t' (S n) ;;
      a <- decode_nat a ;; b <- decode_nat b ;; Some (RLambdaEquality G A A' B t t' a b)
  | 14,[n;G;A;B;f;f';u;u'] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      A <- decode_term A n ;; B <- decode_term B (S n) ;;
      f <- decode_term f n ;; f' <- decode_term f' n ;; u <- decode_term u n ;;
      u' <- decode_term u' n ;; Some (RApplicationEquality G A B f f' u u')
  | 15,[n;G;t;u;A;B;a] => n <- decode_nat n ;; G <- decode_ctx G n ;;
      t <- decode_term t n ;; u <- decode_term u n ;; A <- decode_term A n ;;
      B <- decode_term B n ;; a <- decode_nat a ;; Some (REqualityConversion G t u A B a)
  | _,_ => None
  end.

Definition decode_instance c : option instance :=
  match c with
  | Pair k xs => k <- decode_nat k ;; xs <- decode_list xs ;; decode_fields k xs
  | _ => None
  end.

Theorem instance_roundtrip r : decode_instance (encode_instance r) = Some r.
Proof.
  destruct r; cbn [encode_instance decode_instance]; rewrite nat_roundtrip;
    cbn [bind]; rewrite list_roundtrip; cbn [bind fields decode_fields];
    repeat first [rewrite nat_roundtrip | rewrite ctx_roundtrip |
      rewrite term_roundtrip | rewrite fin_roundtrip | progress cbn [bind]];
    reflexivity.
Qed.

Theorem instance_injective r s : encode_instance r = encode_instance s -> r = s.
Proof.
  intro H; pose proof (instance_roundtrip r) as E.
  rewrite H, instance_roundtrip in E; congruence.
Qed.

End ExplicitRuleCodes.
Print Assumptions ExplicitRuleCodes.judgment_roundtrip.
Print Assumptions ExplicitRuleCodes.judgment_injective.
Print Assumptions ExplicitRuleCodes.instance_sound.
Print Assumptions ExplicitRuleCodes.instance_roundtrip.
Print Assumptions ExplicitRuleCodes.instance_injective.
