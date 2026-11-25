(** Constructor views of the original normal-form worker call trees. *)
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import NormalFormWorkerWork.
Module NormalFormWorkViews.
Import NormalFormWorkerWork.NormalFormWorkerWork.

Lemma sort_view r k n i (tau:Fin k->Term nat n) V w :
 ReplaceWork r k n (𝓤 i) tau V w -> V=𝓤 i /\ w=1.
Proof. intro H;dependent elimination H;auto. Qed.
Lemma variable_view r k n i (tau:Fin k->Term nat n) V w :
 ReplaceWork r k n (var i) tau V w -> V=tau i /\ w=1.
Proof. intro H;dependent elimination H;auto. Qed.
Lemma product_view r k n (A:Term nat k) (B:Term nat (S k)) tau V w :
 ReplaceWork r k n (Π A B) tau V w ->
 exists x y a b, V=Π x y /\ w=S(a+b) /\
 ReplaceWork r k n A tau x a /\ ReplaceWork r (S k) (S n) B (transpose tau) y b.
Proof. intro H;dependent elimination H;eauto 8. Qed.
Lemma lambda_view r k n (A:Term nat k) (B:Term nat (S k)) tau V w :
 ReplaceWork r k n (lam A B) tau V w ->
 exists x y a b, V=lam x y /\ w=S(a+b) /\
 ReplaceWork r k n A tau x a /\ ReplaceWork r (S k) (S n) B (transpose tau) y b.
Proof. intro H;dependent elimination H;eauto 8. Qed.
Lemma application_view r k n (f u:Term nat k) tau V w :
 ReplaceWork r k n (app f u) tau V w ->
 exists x y a b c, w=S(a+b+c) /\
 ReplaceWork r k n f tau x a /\ ReplaceWork r k n u tau y b /\
 ApplyWork r n x y V c.
Proof. intro H;dependent elimination H;eauto 9. Qed.
Lemma beta_view r n (A:Term nat n) (B:Term nat (S n)) u V w :
 ApplyWork r n (lam A B) u V w ->
 exists q h, r=S q /\ w=S h /\ ReplaceWork q (S n) n B (@push nat 0 n u) V h.
Proof. intro H;dependent elimination H;[discriminate|eauto 6]. Qed.
End NormalFormWorkViews.
