(** A contextual boundary for the unchanged ordered resource checker.
    This is an original RAW annotated beta step, not an original-PTS typing
    claim. Root-beta context permutation does not entail preservation of a
    literal ordered classifier beneath an enclosing binder. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.SelfConsistency Require Import ResourceTyping.
Import ListNotations.
Module ResourceSubstitutionBinderOrder.
Import ResourceTyping.ResourceTyping.
Definition one A := rcons A rnil.
Definition F := arrow(one ground)ground.
Definition inner_body : Term nat 2 := app(var fzero)(var(fsucc fzero)).
Definition middle : Term nat 1 := app(lam(𝓤 0)inner_body)(var fzero).
Definition source : Term nat 0 := lam(𝓤 0)middle.
Definition target : Term nat 0 := lam(𝓤 0)(app(var fzero)(var fzero)).
Definition source_type := arrow(rcons ground(one F))ground.
Definition target_type := arrow(rcons F(one ground))ground.
Definition inner_proof := rapp(rvar F)(one(rvar ground)).
Definition source_proof := rabs(rapp(rabs inner_proof)(one(rvar F))).
Definition target_proof := rabs inner_proof.

Theorem contextual_beta : source →ᵝ target.
Proof. apply step_lam_right;change(middle →ᵝ subst inner_body(var fzero));apply step_beta. Qed.
Theorem source_accepts selected : infer selected source source_proof=Some([],source_type).
Proof. reflexivity. Qed.
Theorem target_accepts selected : infer selected target target_proof=Some([],target_type).
Proof. reflexivity. Qed.
Theorem classifiers_distinct : source_type<>target_type.
Proof. discriminate. Qed.
Theorem classifiers_formed : TypeForm source_type /\ TypeForm target_type.
Proof. split;apply typeb_exact;reflexivity. Qed.

(** Stronger than a canonical-output mismatch: every successful target
    certificate starts its bound declaration list with an ARROW type. It
    therefore cannot produce the source classifier, whose first entry is ground.
    The theorem does not say that the target has no resource typing. *)
Theorem target_has_no_source_classifier selected input G :
 infer selected target input<>Some(G,source_type).
Proof.
 destruct input as[t|h db];[destruct t;discriminate|].
 destruct h as[t|h x];[destruct t;try discriminate|discriminate].
 destruct db as[t|h fields];[destruct t;discriminate|].
 destruct h as[t|h x];[destruct t;try discriminate|discriminate].
 destruct fields as[t|df ds];[destruct t;discriminate|].
 destruct df as[t|h T];[destruct t;discriminate|].
 destruct h as[t|h x];[destruct t;try discriminate|discriminate].
 cbn[target infer].
 destruct(typeb T)eqn:HT;[|discriminate].
 destruct T as[t|h fields];[destruct t;discriminate|].
 destruct h as[t|h x];[destruct t;try discriminate|discriminate].
 destruct fields as[t|As B];[destruct t;discriminate|].
 destruct(check_args(infer selected(var(@fzero 0)))As ds)as[D|]eqn:HD;
 cbn[infer]in HD;rewrite HD;cbn[bound outer source_type arrow rcons one ground StructuralCodes.fin_number List.app];discriminate.
Qed.
Theorem no_literal_classifier_preservation selected :
 (exists d,infer selected source d=Some([],source_type)) /\
 ~exists d,infer selected target d=Some([],source_type).
Proof. split;[exists source_proof;apply source_accepts|intros[d H];exact(target_has_no_source_classifier selected d [] H)]. Qed.
End ResourceSubstitutionBinderOrder.
Print Assumptions ResourceSubstitutionBinderOrder.contextual_beta.
Print Assumptions ResourceSubstitutionBinderOrder.source_accepts.
Print Assumptions ResourceSubstitutionBinderOrder.target_accepts.
Print Assumptions ResourceSubstitutionBinderOrder.classifiers_distinct.
Print Assumptions ResourceSubstitutionBinderOrder.classifiers_formed.
Print Assumptions ResourceSubstitutionBinderOrder.target_has_no_source_classifier.
Print Assumptions ResourceSubstitutionBinderOrder.no_literal_classifier_preservation.
