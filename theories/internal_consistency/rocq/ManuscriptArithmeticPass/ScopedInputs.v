(** Inspect a fixed-depth neighbourhood of a raw input. Every constructor
    view comes from the original bounded Scope table in object EA. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticDiscreteOrder ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticDomainSyntax.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Inductive branch X := atom_view (v:bool) (code value:term) | node_view (q:ArithmeticBinaryConstructors.mode) (l r:X).
Arguments atom_view {X}. Arguments node_view {X}.
Fixpoint tree d : Type := match d with 0=>term | S i=>branch (tree i) end.
Definition unary_tag (v:bool) := if v then TVar else TSort.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Fixpoint value d : tree d -> term := match d with
 | 0=>fun x=>x | S j=>fun t=>match t with
 | atom_view v a _=>unary (unary_tag v) a
 | node_view q l r=>binary (tag q) (value j l) (value j r) end end.
Fixpoint rename_tree d f : tree d -> tree d := match d with
 | 0=>rn f | S j=>fun t=>match t with
 | atom_view v a i=>atom_view v (rn f a)(rn f i)
 | node_view q l r=>node_view q (rename_tree j f l)(rename_tree j f r) end end.
Lemma value_ren d f (t:tree d): rn f (value d t)=value d (rename_tree d f t).
Proof. induction d;[reflexivity|];destruct t;cbn [value rename_tree];
 [apply ArithmeticArgumentPruning.unary_rename|rewrite ArithmeticBinaryConstructors.binary_rename,!IHd;reflexivity]. Qed.
Fixpoint certified d G B T n : tree d -> Type := match d with
 | 0=>fun t=>derives G(sc B T n t)
 | S j=>fun t=>(derives G(sc B T n (value _ t)) * match t with
   | atom_view _ a i=>derives G(fact T (Succ B) Natural [a;i])
   | node_view q l r=>certified j G B T n l * certified j G B T (next q n) r end)%type end.
Definition scope_of d G B T n (t:tree d) : certified d G B T n t->derives G(sc B T n (value d t)).
Proof. destruct d;[exact (fun x=>x)|apply fst]. Qed.
Lemma transport d G J B T n f (m:moves G J f)(t:tree d) : certified d G B T n t ->
 certified d J (rn f B)(rn f T)(rn f n) (rename_tree d f t).
Proof.
 revert n t;induction d;intros n t c.
 - pose proof(m _ c) as Z;rewrite sc_ren in Z;exact Z.
 - destruct c as [root kids]. split.
   + pose proof(m _ root)as R;rewrite sc_ren,value_ren in R;exact R.
   + destruct t as [v a i|q l r].
     * pose proof(m _ kids) as N;rewrite fact_rename in N;exact N.
     * split;[apply IHd,(fst kids)|].
       rewrite <-(ArithmeticBinaryConstructors.next_rename q n f);apply IHd,(snd kids).
Qed.
Lemma refl_move G : moves G G (fun i=>i).
Proof. intros A H;now rewrite ArithmeticInductionSyntax.rename_identity. Qed.
Lemma compose_move G J K f g (a:moves G J f)(b:moves J K g):moves G K (fun i=>g(f i)).
Proof. intros A H;pose proof(b _ (a _ H)) as C;now rewrite ArithmeticDomainSyntax.rename_formula_comp in C. Qed.
Definition scope_eq G B T n s t (E:derives G(Eq s t))(D:derives G(sc B T n s)):derives G(sc B T n t).
Proof. eapply two_equal;[apply eq_reflexivity|exact E|exact D]. Qed.
Definition open_tree d : forall G B T n s Z,derives G(old B T)->derives G(sc B T n s)->
 (forall J f,moves G J f->forall t:tree d, certified d J (rn f B)(rn f T)(rn f n)t ->
  derives J(Eq (value d t)(rn f s))->derives J(rename_formula f Z))->derives G Z.
Proof.
 induction d as [|j rec];intros G B T n s Z M S0 use.
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z).
   apply (use _ _ (refl_move G) s); rewrite !ArithmeticClauseRenaming.term_identity; [exact S0|apply eq_reflexivity].
 - eapply (open_scope _ _ _ _ _ _ M S0);intros J f m q x y E D.
   pose proof(m _ S0)as sn;rewrite sc_ren in sn.
   pose (root:=scope_eq _ _ _ _ _ _ (symmetry _ _ _ E) sn).
   destruct q.
   1:apply (use _ _ m (atom_view false x y));[split;[exact root|exact D]|exact E].
   1:apply (use _ _ m (atom_view true x y));[split;[exact root|exact D]|exact E].
   all: pose proof(m _ M) as mm;unfold old in mm;rewrite model_rename in mm;
    let mode:=lazymatch type of E with
     |derives _ (Eq (form pi _ _) _)=>constr:(ArithmeticBinaryConstructors.PiNode)
     |derives _ (Eq (form lambda _ _) _)=>constr:(ArithmeticBinaryConstructors.LamNode)
     |derives _ (Eq (form app _ _) _)=>constr:(ArithmeticBinaryConstructors.AppNode) end in
    pose (p:=mode);
    eapply (rec J _ _ _ x _ mm (and_left _ _ _ D));intros K g h l cl el;
    pose proof(h _ mm)as m2;rewrite model_rename in m2;
    pose proof(h _ (and_right _ _ _ D))as sr;rewrite sc_ren in sr;
    eapply (rec K _ _ _ (rn g y) _ m2 sr);intros L u more r cr er;
    rewrite !ArithmeticDomainSyntax.rename_formula_comp;
    eapply (use L _ (compose_move _ _ _ _ _ (compose_move _ _ _ _ _ m h) more)
      (node_view p (rename_tree j u l) r)).
   all: assert (pair_eq:derives L(Eq (value (Datatypes.S j) (node_view p (rename_tree j u l) r))
       (rn (fun i=>u (g(f i))) s))).
   all: try (pose proof(more _ el)as le;cbn [rename_formula] in le;rewrite value_ren in le;
     pose proof(more _ (h _ E)) as outer;cbn [rename_formula] in outer;rewrite !form_ren,!rename_term_comp in outer;
     eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact le|exact er]|];
     rewrite !rename_term_comp;exact outer).
   all: try exact pair_eq.
   all: split;[eapply scope_eq;[apply symmetry;exact pair_eq|];
     pose proof ((compose_move _ _ _ _ _ (compose_move _ _ _ _ _ m h) more) _ S0) as R;rewrite sc_ren in R;exact R|].
   all:split;[pose proof(transport _ _ _ _ _ _ _ more l cl)as R;rewrite !rename_term_comp in R;exact R|
     cbn [next] in *; repeat first [progress cbn [rename_term] in cr|rewrite rename_term_comp in cr];exact cr].
Qed.

Definition open_pair i j G B T n s h Z (M:derives G(old B T))
 (P:derives G(sc B T n s))(Q:derives G(sc B T n h))
 (use:forall J f,moves G J f->forall (v:tree i)(w:tree j),
  certified i J (rn f B)(rn f T)(rn f n)v->certified j J (rn f B)(rn f T)(rn f n)w->
  derives J(Eq (value i v)(rn f s))->derives J(Eq (value j w)(rn f h))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (open_tree i _ _ _ _ _ _ M P);intros J f m v cert E.
 pose proof(m _ M)as mm;unfold old in mm;rewrite model_rename in mm.
 pose proof(m _ Q)as qq;rewrite sc_ren in qq.
 eapply (open_tree j _ _ _ _ _ _ mm qq);intros K g more w cw F;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use K _ (compose_move _ _ _ _ _ m more) (rename_tree i g v) w).
 - pose proof(transport _ _ _ _ _ _ _ more _ cert)as c;rewrite !rename_term_comp in c;exact c.
 - rewrite !rename_term_comp in cw;exact cw.
 - pose proof(more _ E)as e;cbn [rename_formula] in e;rewrite value_ren,rename_term_comp in e;exact e.
 - cbn [rename_formula] in F;rewrite rename_term_comp in F;exact F.
Qed.

Definition shape_of d (t:tree (S d)) := match t with
 | atom_view true _ _=>index|atom_view false _ _=>universe
 | node_view ArithmeticBinaryConstructors.PiNode _ _=>pi
 | node_view ArithmeticBinaryConstructors.LamNode _ _=>lambda
 | node_view ArithmeticBinaryConstructors.AppNode _ _=>app end.
Definition first d (t:tree (S d)) := match t with atom_view _ a _=>a | node_view _ l _=>value d l end.
Definition second d (t:tree (S d)) := match t with atom_view _ _ i=>i | node_view _ _ r=>value d r end.
Lemma physical d t : form (shape_of d t)(first d t)(second d t)=value (S d) t.
Proof. destruct t as [[]|[]];reflexivity. Qed.
Definition first_limit d G B T n t (C:certified (S d) G B T n t):derives G(Le (first d t) B).
Proof. destruct t as [v a i|q l r];destruct C as [P K].
 - exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 K)).
 - exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 (scope_of _ _ _ _ _ _ (fst K)))).
Qed.
Definition second_limit d G B T n t (C:certified (S d) G B T n t):derives G(Le (second d t) B).
Proof. destruct t as [v a i|q l r];destruct C as [P K].
 - exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 K)).
 - exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 (scope_of _ _ _ _ _ _ (snd K)))).
Qed.
