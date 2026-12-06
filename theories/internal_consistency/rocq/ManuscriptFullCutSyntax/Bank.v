(** Pay original Substitute addresses from the visible full wires. The
    receiver can be chosen before the local syntax case is inspected. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeSerialization ArithmeticSerializationBounds
 ArithmeticCallSyntax ArithmeticCallArguments ArithmeticBinaryConstructors ArithmeticSubstitutionConstructors
 ArithmeticSubstitutionBinaryConstructors ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw X P:=(model X P(Succ X)).
Definition cut X P k u a b:=fact P(Succ X)Substitute[k;u;a;b].
Definition lift X P u v:=fact P(Succ X)Shift[Zero;u;v].
Lemma cut_ren X P k u a b f:rename_formula f(cut X P k u a b)=
 cut(rename_term f X)(rename_term f P)(rename_term f k)(rename_term f u)(rename_term f a)(rename_term f b).
Proof. apply fact_rename. Qed.
Record frame G B X P k u : Type:=Frame {
 model0:derives G(raw X P);room:le G(Workspace.price B)X;
 cutoff:le G k B; operand:le G u B; code:derives G(fact P(Succ X)Code[u])
}.
Arguments model0 {_ _ _ _ _ _} _.
Arguments room {_ _ _ _ _ _} _.
Arguments cutoff {_ _ _ _ _ _} _.
Arguments operand {_ _ _ _ _ _} _.
Arguments code {_ _ _ _ _ _} _.

Theorem from_scope G B X P k u V H n (src:derives G(raw V H))(dst:derives G(raw X P))
 (fee:le G(Workspace.price B)X)(inc:le G V B)(kc:le G k B)
 (sc:derives G(fact H(Succ V)Scope[n;u])):frame G B X P k u.
Proof.
 pose proof(Workspace.pay G(ArithmeticSerializationBounds.limit(Var 0))(fun _=>V) B
  ltac:(vm_compute;lia)(fun _=>inc))as serial.
 rewrite ArithmeticSerializationBounds.limit_subst in serial.
 exact(Frame _ _ _ _ _ _ dst fee kc(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 sc)inc)
 (ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ src dst(transitive _ _ _ _ serial fee)sc)).
Qed.
Definition address G B X P k u s t (bank:frame G B X P k u)(l:le G s B)(r:le G t B):
 le G(invoke Substitute[k;u;s;t])X.
Proof.
 pose proof(Workspace.pay G(invoke Substitute[Var 0;Var 1;Var 2;Var 3])
  (fun i=>nth i[k;u;s;t]Zero)B ltac:(vm_compute;lia)
  ltac:(intros [|[|[|[|i]]]];first[exact(cutoff bank)|exact(operand bank)|exact l|exact r|destruct i;apply zero]))as bill.
 rewrite ArithmeticCallSyntax.invoke_subst in bill;exact(transitive _ _ _ _ bill(room bank)).
Qed.
Lemma endpoints G X P k u s t x y (left:derives G(Eq s x))(right:derives G(Eq t y))
 (row:derives G(cut X P k u s t)):derives G(cut X P k u x y).
Proof. exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
 (eq_reflexivity _ _)(eq_reflexivity _ _)left right row). Qed.
Theorem join G B X P k u kind v a b x y (bank:frame G B X P k u)
 (old:le G(binary(tag kind)a b)B)(new:le G(binary(tag kind)x y)B)
 (link:derives G(ArithmeticSubstitutionBinaryConstructors.link kind P(Succ X)u v))
 (left:derives G(cut X P k u a x))(right:derives G(cut X P(next kind k)v b y)):
 derives G(cut X P k u(binary(tag kind)a b)(binary(tag kind)x y)).
Proof. exact(ArithmeticSubstitutionConstructors.node _ _ _ _ _ _ _ _ _ _ _ (model0 bank)link left right
  (address _ _ _ _ _ _ _ _ bank old new)). Qed.
Print Assumptions from_scope.
Print Assumptions join.
