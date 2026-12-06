(** A table entry for one original rule. All premises are syntactic sequents.
    Admission of the entry uses only the local rule, including its side conditions. *)
From Stdlib Require Import Lists.List.
From DirectWindow Require Import Window Replay Sequent.
Import E ListNotations.
Inductive instance : list sequent -> sequent -> Type :=
| hyp G a : In a G -> instance [] (G,a)
| ax G a : A.axiom a -> instance [] (G,a)
| wk G H a : incl G H -> instance [(G,a)] (H,a)
| ren G a f : instance [(G,a)] (map(rename_formula f)G,rename_formula f a)
| ii G a b : instance [(a::G,b)] (G,Imp a b)
| ie G a b : instance [(G,Imp a b);(G,a)] (G,b)
| ai G a b : instance [(G,a);(G,b)] (G,And a b)
| al G a b : instance [(G,And a b)] (G,a)
| ar G a b : instance [(G,And a b)] (G,b)
| ol G a b : instance [(G,a)] (G,Or a b)
| ore G a b : instance [(G,b)] (G,Or a b)
| oe G a b c : instance [(G,Or a b);(a::G,c);(b::G,c)] (G,c)
| fe G a : instance [(G,Bot)] (G,a)
| lem G a : instance [] (G,Or a(Not a))
| ui G a : instance [(map shift_formula G,a)] (G,All a)
| ue G a t : instance [(G,All a)] (G,inst t a)
| ei G a t : instance [(G,inst t a)] (G,Ex a)
| ee G a b : instance [(G,Ex a);(a::map shift_formula G,shift_formula b)] (G,b)
| eqr G t : instance [] (G,Eq t t)
| eqs G s t a : instance [(G,Eq s t);(G,inst s a)] (G,inst t a).
Theorem local (em:forall P:Prop,P \/ ~P) : forall p q (i:instance p q), Forall valid p -> valid q.
Proof.
 intros p q i;destruct i;intros parts;
 repeat match goal with h:Forall _ (_::_) |- _ => inversion h;clear h;subst end;
 unfold valid in *;cbn [fst snd] in *;intros v ctx;cbn [holds Not] in *.
 - auto.
 - apply A.axioms_true;assumption.
 - eauto.
 - apply rename_formula_value;apply H1;intros b inside;apply rename_formula_value,ctx,in_map,inside.
 - intro ha;apply H1;intros b0 [<-|inside];auto.
 - eauto.
 - eauto.
 - destruct(H1 v ctx);auto.
 - destruct(H1 v ctx);auto.
 - auto.
 - auto.
 - destruct(H1 v ctx);match goal with H:forall _ , _ -> holds _ c |- _ => idtac end;
   first [apply H2;intros b0 [<-|inside];solve [auto]|apply H3;intros b0 [<-|inside];solve [auto]|apply H4;intros b0 [<-|inside];solve [auto]].
 - contradiction (H1 v ctx).
 - apply em.
 - intro x;apply H1;intros b inside;apply in_map_iff in inside as [c [<- m]];apply shift_formula_value,ctx,m.
 - apply inst_value;apply H1,ctx.
 - exists(term_value v t);apply inst_value,H1,ctx.
 - destruct(H1 v ctx)as [x ha];apply (proj1(shift_formula_value b v x));match goal with H:forall v, _ -> holds v (shift_formula b) |- _=>apply H end.
   intros c [<-|inside];auto;apply in_map_iff in inside as [z [<- m]];apply shift_formula_value,ctx,m.
 - reflexivity.
 - apply (A.equality_replacement_true s t a v);auto.
 cbn [holds];auto.
Qed.
Definition clause p q := fold_right Imp (sentence q)(map sentence p).
Theorem standard (em:forall P:Prop,or P (~P)) p q (i:instance p q) v : holds v(clause p q).
Proof.
 unfold clause;apply context_value;intros all;apply closed;apply(local em _ _ i).
 apply Forall_forall;intros x member;apply(proj1(closed x v));apply all,in_map,member.
Qed.
Print Assumptions standard.
