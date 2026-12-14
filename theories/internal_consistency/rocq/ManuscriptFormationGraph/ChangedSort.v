(** Right-body transport for a principal sort under an actual changed
    annotation. Build the changed WF proof from the chosen right-domain
    formation, then the sort rule. Both heights follow the chosen child. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationDepth Require SymbolicRules Symbolic.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation px:=Workspace.price.
(** d,D,n,ds,right annotation,its grade,grade value,domain proof,height,
    sort index,sort index value. *)
Definition app_context (v:env):=SymbolicRules.root SymbolicRules.extend v.
Definition body_fields (v:env):=SymbolicRules.get[v 3;ext(v 1)(v 4);Succ(v 2);Zero;v 9;v 10;Zero;app_context v;Succ(v 8)].
Definition written (v:env):=SymbolicRules.root SymbolicRules.sort(body_fields v).
Theorem from_domain G B Q R V H v
 (target:derives G(model Q R(Succ Q)))(height:derives G(Depth.model V H))(small:Workspace.small G v B)
 (rw:derives G(Le(px(px B))Q))(dw:derives G(Le(px(px(px B)))V))
 (guards:facts G Q R(SymbolicRules.guards SymbolicRules.extend v))
 (index:derives G(rr Q R Natural[v 9;v 10]))
 (dom:derives G(rr Q R Tree[v 7;tj(v 0)(v 1)(v 4)(U(v 5))]))
 (dep:derives G(Depth.tree V H(v 7)(v 8))):
 derives G(And(rr Q R Tree[written v;tj(v 3)(ext(v 1)(v 4))(U(v 9))(U(nc 0))])
               (Depth.tree V H(written v)(Succ(Succ(v 8))))).
Proof.
 pose(local_raw:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(px B))rw).
 pose(local_depth:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(px(px B)))dw).
 pose(ctx:=Symbolic.construct G Q R V H B SymbolicRules.extend v target height small local_raw local_depth guards dom dep).
 pose(cx:=fst(snd guards)). pose(scope:=fst(snd(snd guards))). pose(next:=fst(snd(snd(snd(snd guards))))).
 Ltac charge v small t:=exact(Workspace.pay _ t v _ ltac:(vm_compute;lia) small).
 assert(fit:Workspace.small G(body_fields v)(px B)).
 { intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];
   first[charge v small (Var 3)|charge v small (ext(Var 1)(Var 4))|charge v small (Succ(Var 2))|apply zero|charge v small (Var 9)|charge v small (Var 10)|
    charge v small (app_context Var)|charge v small (Succ(Var 8))|destruct i;apply zero]. }
 assert(extended:derives G(rr Q R Context[Succ(v 2);ext(v 1)(v 4)])).
 { apply(ArithmeticContextConstructors.extension _ _ _ _ _ _ target cx scope).
   eapply transitive;[|exact local_raw];charge v small (invoke Context[Succ(Var 2);ext(Var 1)(Var 4)]). }
 exact(Symbolic.construct G Q R V H (px B) SymbolicRules.sort (body_fields v) target height fit rw dw
    (next,(extended,(index,tt))) (and_left _ _ _ ctx)(and_right _ _ _ ctx)).
Qed.
Print Assumptions from_domain.
