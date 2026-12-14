(** Rebuild caps in a fixed receiver at the price of its raw service
    width. The old latent head bound can be arbitrarily large. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Import DegreeCaps CapPrices StayedLambda Rehead.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticHornModelSubstitution
 ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Definition ready V D W R k:=And(table V W R D)(And(model W R(Succ W))(And(Le k W)(Le(Workspace.price W)V))).
Lemma ready_sub V D W R k e:subst_formula e(ready V D W R k)=
 ready(subst_term e V)(subst_term e D)(subst_term e W)(subst_term e R)(subst_term e k).
Proof. unfold ready,Workspace.price;cbn [subst_formula];rewrite table_sub,ArithmeticHornModelSubstitution.original_model_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma ready_ren V D W R k f:rename_formula f(ready V D W R k)=
 ready(rename_term f V)(rename_term f D)(rename_term f W)(rename_term f R)(rename_term f k).
Proof. unfold ready,table,Workspace.price;cbn [rename_formula];rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename,
 model_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition limit (active:bool) (W k:term):=if active then k else W.
Definition eligible (active:bool) x k:=if active then Le x k else Eq Zero Zero.
Definition move G V D s h z k x y t j (S:derives G(Eq s x))(H:derives G(Eq h y))(Z:derives G(Eq z t))(K:derives G(Eq k j))
 (P:derives G(cap V D s h z k)):derives G(cap V D x y t j).
Proof. eapply(ArithmeticFactTransport.transport _ _ _ _ [s;h;z;k]);exact(S,(H,(Z,(K,tt))))||exact P. Qed.
Lemma cap_ren V D s h z k f:rename_formula f(cap V D s h z k)=cap(rename_term f V)(rename_term f D)(rename_term f s)(rename_term f h)(rename_term f z)(rename_term f k).
Proof. apply fact_rename. Qed.
Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Local Ltac node i regs M:=
 lazymatch type of M with derives ?G (ready ?V ?D ?W ?R ?k)=>apply(CapPrices.funded G V W R D i regs W (l _ _ _ M));[|exact(r _ _ _(r _ _ _(r _ _ _ M)))| | |] end.
Lemma sort G V D W R k z ca (M:derives G(ready V D W R k))(Z:derives G(Le z W))(N:derives G(Le ca W)):
 derives G(cap V D(unary TSort ca)SubjectTags.zero_sort z k).
Proof. node sort_node (fun i=>nth i[z;k;ca]Zero) M;[intros [|[|[|j]]];first[exact Z|exact N|exact(l _ _ _(r _ _ _(r _ _ _ M)))|destruct j;apply zero]|exact tt|exact tt|apply eq_reflexivity]. Qed.
Lemma var G V D W R k z ca (M:derives G(ready V D W R k))(Z:derives G(Le z W))(N:derives G(Le ca W)):
 derives G(cap V D(unary TVar ca)(unary TVar ca)z k).
Proof. node var_node (fun i=>nth i[z;k;ca]Zero) M;[intros [|[|[|j]]];first[exact Z|exact N|exact(l _ _ _(r _ _ _(r _ _ _ M)))|destruct j;apply zero]|exact tt|exact tt|apply eq_reflexivity]. Qed.
Lemma product G V D W R k z a b (M:derives G(ready V D W R k))(Z:derives G(Le z W))(A:derives G(Le a W))(B:derives G(Le b W)):
 derives G(cap V D(binary TPi a b)SubjectTags.zero_sort z k).
Proof. node product_node (fun i=>nth i[z;k;a;b]Zero) M;[intros [|[|[|[|j]]]];first[assumption|exact(l _ _ _(r _ _ _(r _ _ _ M)))|destruct j;apply zero]|exact tt|exact tt|apply eq_reflexivity]. Qed.
Lemma application G V D W R k z a b h v (M:derives G(ready V D W R k))(Z:derives G(Le z W))
 (A:derives G(Le a W))(B:derives G(Le b W))(H:derives G(Le h W))(U:derives G(Le v W))
 (left:derives G(cap V D a h k k))(right:derives G(cap V D b v W k)):derives G(cap V D(binary TApp a b)(binary TApp h v)z k).
Proof. node app_node (fun i=>nth i[z;k;a;b;h;v;W]Zero) M;
 [intros [|[|[|[|[|[|[|j]]]]]]];cbn [nth];first[assumption|apply reflexive|exact(l _ _ _(r _ _ _(r _ _ _ M)))|destruct j;apply zero]|
 exact(left,(right,tt))|exact tt|apply eq_reflexivity]. Qed.
Lemma lambda G V D W R k z a b ca cb h i j g (M:derives G(ready V D W R k))(Z:derives G(Le z W))
 (A:derives G(Le a W))(B:derives G(Le b W))(H:derives G(Le h W))(nums:derives G(numbers W R ca cb i j g))
 (guard:derives G(Le g z))(body:derives G(cap V D b h W k)):derives G(cap V D(binary TLam a b)(binary TLam(SubjectTags.grades ca cb)h)z k).
Proof. node lambda_node (fun n=>nth n[z;k;a;b;ca;cb;h;W;i;j;g]Zero) M.
 - intros [|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]];cbn [nth];first[assumption|apply reflexive|exact(l _ _ _(r _ _ _(r _ _ _ M)))|
   exact(Workspace.field _ _ _ _ _ 0 (l _ _ _ nums))|exact(Workspace.field _ _ _ _ _ 0 (l _ _ _(r _ _ _ nums)))|
   exact(Workspace.field _ _ _ _ _ 1 (l _ _ _ nums))|exact(Workspace.field _ _ _ _ _ 1 (l _ _ _(r _ _ _ nums)))|
   exact(Workspace.field _ _ _ _ _ 2 (r _ _ _(r _ _ _ nums)))|destruct n;apply zero].
 - exact(body,tt).
 - exact(l _ _ _ nums,(l _ _ _(r _ _ _ nums),(r _ _ _(r _ _ _ nums),tt))).
 - exact guard.
Qed.
