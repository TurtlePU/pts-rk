(** Context evidence is an actual subtree of auxiliary typing data. In
    particular a product body's context supplies its normalized domain
    classifier; no extra source premise or duplicate cache is required. *)
From Stdlib Require Import Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NormalizedTypeJudgments.

Module NormalizedTypeStructure.
Import NormalizedTypeJudgments.NormalizedTypeJudgments.

Fixpoint wf_size {n G} (W : @wf n G) : nat :=
  match W with
  | wf_empty => 1
  | wf_extend _ _ _ P _ => S (typ_size P)
  end
with typ_size {n G t T} (P : @typ n G t T) : nat :=
  match P with
  | typ_sort _ _ W | typ_variable _ _ W => S (wf_size W)
  | typ_product _ _ _ _ _ _ _ PA _ PB => S (typ_size PA+typ_size PB)
  | typ_lambda _ _ _ _ _ _ _ _ PAnn _ PA PB _ Pt =>
      S (typ_size PAnn+typ_size PA+typ_size PB+typ_size Pt)
  | typ_application _ _ _ _ _ _ _ _ _ _ _ Pf Pu PUN PA PB PC _ _ _ =>
      S (typ_size Pf+typ_size Pu+typ_size PUN+typ_size PA+typ_size PB+typ_size PC)
  end.

Fixpoint context_of_typ {n G t T} (P : @typ n G t T) : wf G :=
  match P with
  | typ_sort _ _ W | typ_variable _ _ W => W
  | typ_product _ _ _ _ _ _ _ PA _ PB => context_of_typ PA
  | typ_lambda _ _ _ _ _ _ _ _ PAnn _ PA PB _ Pt => context_of_typ PAnn
  | typ_application _ _ _ _ _ _ _ _ _ _ _ Pf Pu PUN PA PB PC _ _ _ => context_of_typ Pf
  end.

Theorem context_size :
  (forall n (G : Ctx nat n), wf G -> True) /\
  (forall n (G : Ctx nat n) t T (P : typ G t T),
    wf_size (context_of_typ P)<typ_size P).
Proof.
  apply judgment_induction; intros; cbn [context_of_typ typ_size wf_size]; try exact I; lia.
Qed.

Definition declared_type {n G} (W : @wf n G) :
  match G return Type with ε=>unit | D & A=>sigT (fun a : nat=>typ D A (𝓤 a)) end :=
  match W with
  | wf_empty=>tt
  | wf_extend D A a P _=>existT _ a P
  end.
Definition context_declaration n (G : Ctx nat n) A (W : wf (G & A)) :
  sigT (fun a : nat=>typ G A (𝓤 a)) := declared_type W.

Lemma context_declaration_size n (G : Ctx nat n) A (W : wf (G & A)) :
  typ_size (projT2 (context_declaration n G A W))<wf_size W.
Proof. dependent elimination W; change (typ_size t<S (typ_size t)); lia. Qed.

Definition body_domain n (G : Ctx nat n) A t T (P : typ (G & A) t T) :
  sigT (fun a : nat=>typ G A (𝓤 a)) := context_declaration n G A (context_of_typ P).

Theorem body_domain_smaller n (G : Ctx nat n) A t T (P : typ (G & A) t T) :
  typ_size (projT2 (body_domain n G A t T P))<typ_size P.
Proof.
  pose proof (proj2 context_size _ _ _ _ P) as HP.
  pose proof (context_declaration_size _ _ _ (context_of_typ P)) as HD.
  unfold body_domain; lia.
Qed.

End NormalizedTypeStructure.
Print Assumptions NormalizedTypeStructure.context_size.
Print Assumptions NormalizedTypeStructure.context_declaration.
Print Assumptions NormalizedTypeStructure.context_declaration_size.
Print Assumptions NormalizedTypeStructure.body_domain.
Print Assumptions NormalizedTypeStructure.body_domain_smaller.
