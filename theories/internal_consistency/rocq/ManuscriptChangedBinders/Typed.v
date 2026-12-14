(** Install the three selected physical proofs and the shift witnesses
    into the source frame of measured context transport. *)
From Stdlib Require Import List Lia.
From ManuscriptChangedBinders Require Images Witness.
From ManuscriptMeasuredRebase Require Public.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptChangedDomain Require Guards.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticShiftConstructors ArithmeticModelCarrier
 ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation px:=Workspace.price.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Definition declaration(v:env) right:=tj(v 0)(v 1)(if right:bool then v 5 else v 4)(U(v 10)).
Definition inner(v:env) right x t:=tj(v 3)(ext(v 1)(if right:bool then v 5 else v 4))x t.
Definition edge(v:env):=ej(v 0)(v 1)(v 4)(v 5)(U(v 10)).
Definition regs (v:env) c h cd hd A1 C1 dd i:=nth i
 [v 0;v 1;v 2;v 3;v 5;v 10;v 12;cd;hd;v 4;U(v 10);c;h;A1;U(v 10);C1;dd]Zero.
Definition guards_move G J f W R v(m:mv G J f)(D:Guards.source G W R v):Guards.source J(rn f W)(rn f R)(act f v).
Proof. destruct D;constructor;repeat match goal with d:derives G _|-_=>let a:=fresh in pose proof(m _ d)as a;clear d;
 rewrite fact_rename in a;cbn [map rename_term]in a end;assumption. Defined.
Lemma guards_copy G W R Q S v(src:derives G(model W R(Succ W)))(dst:derives G(model Q S(Succ Q)))(grow:le G W Q)
 (D:Guards.source G W R v):Guards.source G Q S v.
Proof. destruct D;constructor;apply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow src dst);assumption. Qed.
Lemma fits G W R H (a:env)(D:Site.rows G W R W H a) i (slot:i<17):le G(a i)W.
Proof.
 destruct D;unfold Depth.tree,Depth.row in *.
 do 17 (destruct i as [|i];[
  multimatch goal with H:derives _ (fact _ _ _ _) |- _=>
   first[exact(Workspace.field _ _ _ _ _ 0 H)|exact(Workspace.field _ _ _ _ _ 1 H)|exact(Workspace.field _ _ _ _ _ 2 H)]end|]);lia.
Qed.
Theorem install G B R H S v d q x t c h cd hd p l A1 C1 x1 t1 dd
 (a:=regs v c h cd hd A1 C1 dd)
 (raw:derives G(model B R(Succ B)))(md:derives G(Depth.model B H))(dst:derives G(model(px B)S(Succ(px B))))
 (src:Guards.source G B R v)(domain:derives G(row B R Tree[d;edge v]))
 (xt:derives G(row B R Scope[Succ(v 2);x]))(tt:derives G(row B R Scope[Succ(v 2);t]))
 (rank_type:derives G(row B R Scope[v 2;U(v 10)]))(rank_shift:derives G(row B R Shift[Zero;U(v 10);U(v 10)]))
 (chosen:derives G(Witness.three B R H(declaration v false)(declaration v true)(inner v false x t)d q c h cd hd p l))
 (physical:derives G(Images.acts B R(v 2)(v 4)(v 5)x t A1 C1 x1 t1 dd)):
 Public.inputs G B S B H a d p l x t x1 t1.
Proof.
 destruct src as [dn ctx ds A C B0 C0 op alpha beta grade max].
 pose(old:=and_left _ _ _ chosen);pose(decl:=and_left _ _ _(and_right _ _ _ chosen));pose(body:=and_right _ _ _(and_right _ _ _ chosen)).
 pose(first:=and_left _ _ _ physical);pose(second:=and_left _ _ _(and_right _ _ _ physical)).
 pose(aa:=and_left _ _ _ first);pose(cc:=and_right _ _ _ first).
 pose(inc:=ArithmeticTermTowerBounds.increasing 256 G B).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact G B(px B)R S k xs inc raw dst).
 assert(site:Site.rows G B R B H a).
 { constructor;first[exact dn|exact ctx|exact C|exact alpha|exact ds|exact(and_left _ _ _ decl)|
    exact(and_left _ _ _(and_right _ _ _ decl))|exact(and_left _ _ _ old)|exact(and_left _ _ _(and_right _ _ _ old))|
    exact A|exact rank_type|exact(and_left _ _ _ aa)|exact rank_shift|exact(and_left _ _ _ cc)|exact(and_right _ _ _ cc)|
    exact(and_right _ _ _(and_right _ _ _ physical))]. }
 exact(Public.Inputs G B S B H a d p l x t x1 t1 (ManuscriptStandaloneWeak.Site.widen _ _ _ _ _ _ _ _ raw dst inc site)dst md inc
   (fits _ _ _ _ _ site)(copy _ _ domain)(copy _ _(and_left _ _ _ body))(and_left _ _ _(and_right _ _ _ body))
   (copy _ _ xt)(copy _ _ tt)(copy _ _(and_left _ _ _(and_left _ _ _ second)))(copy _ _(and_left _ _ _(and_right _ _ _ second)))).
Qed.
Print Assumptions install.
