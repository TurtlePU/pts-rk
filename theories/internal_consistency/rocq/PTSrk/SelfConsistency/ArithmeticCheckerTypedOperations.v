(** Agreement needed by the sixteen rule clauses, on their literal scoped
    fields. This uses the original annotated substitution and context lookup. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ContextLookupCodes
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerMeaning ArithmeticCheckerOperations.
Import ListNotations.
Module ArithmeticCheckerTypedOperations.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerMeaning.ArithmeticCheckerMeaning
 ArithmeticCheckerOperations.ArithmeticCheckerOperations ContextLookupCodes.ContextLookupCodes.
Lemma encoded_equal a b:enc a=enc b->a=b.
Proof. apply ArithmeticTreeCodes.encode_injective. Qed.
Lemma typed_substitution n (B:Term nat(S n))(u:Term nat n)uc bc out:
 enc(encode_term u)=uc->enc(encode_term B)=bc->meaning Substitute[0;uc;bc;out]->
 enc(encode_term(subst B u))=out.
Proof.
 intros <- <-[v[a[d[EV[EA[ED HR]]]]]].
 apply encoded_equal in EV,EA;subst v a.
 pose proof(raw_subst_encode B u)as E;unfold raw_subst in E.
 rewrite(replace_agreement(encode_term B)(replacement 0(encode_term u))
   (substitution_environment(encode_term u)))in HR by apply replacement_zero.
 rewrite E in HR;inversion HR;subst d;exact ED.
Qed.
Lemma typed_lookup n(G:Ctx nat n)k(i:Fin n)gc out:
 enc(encode_ctx G)=gc->decode_fin n k=Some i->meaning Lookup[gc;k;out]->
 enc(encode_term(G!!i))=out.
Proof.
 intros <- EI[g[a[EG[EA HR]]]].
 apply encoded_equal in EG;subst g.
 pose proof(decoded_lookup_exact(encode_ctx G)n G k i(ctx_roundtrip G)EI)as E.
 rewrite E in HR;inversion HR;subst a;exact EA.
Qed.
End ArithmeticCheckerTypedOperations.
Print Assumptions ArithmeticCheckerTypedOperations.typed_substitution.
