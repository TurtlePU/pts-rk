(** Specialize a diagram implication to a finite Boolean column table.
    Its assumptions are curried Horn clauses. At a false conclusion the
    selected method returns an argument from a false input column. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic DirectRFiniteTables.
From DirectWindow Require Import Proposition Sheet Fold Ports.
Import Core CommonCodes Structural NegativeLogic FiniteTables ListNotations.
Definition bits_entry bits i := nth i bits false.
Definition ty bits i := truth(bits_entry bits i).
Definition entries := map truth.
Definition table bits := test(entries bits).
Lemma sort_bit b : Typed ε (truth b)(𝓤 1).
Proof. destruct b;[apply top_formation|apply bottom_formation]. Qed.
Lemma table_sorted bits : Typed ε (table bits)(reader 0(length bits)).
Proof. unfold table;replace(length bits)with(length(entries bits))by apply map_length.
 apply test_typed,Forall_map,Forall_forall;intros;apply sort_bit. Qed.
Lemma table_read bits i : app(table bits)(point(length bits)i) =ᵝ ty bits i.
Proof. unfold table;replace(length bits)with(length(entries bits))by apply map_length.
 etransitivity;[apply test_point|]. unfold entries,bits_entry,ty;induction bits as [|b l ih] in i|-*;
 destruct i;cbn [nth map bits_entry truth];try reflexivity;apply ih. Qed.
Lemma agrees {n} (F H:nat->Term nat n) a (same:forall i,F i =ᵝ H i) :
 meaning F a =ᵝ meaning H a.
Proof. induction a;cbn [meaning];auto using arrow_beta. Qed.
Definition vals {n} bits i := @lift_closed n (ty bits i).
Lemma at_table {n} (G:Ctx nat n) bits a f
 (fn:Typed G f(lift_closed(signature(length bits)a))) :
 Typed G (app f(lift_closed(table bits))) (meaning(vals bits)a).
Proof.
 pose proof(lift_closed_typed G _ _ (table_sorted bits))as tab.
 unfold signature,lift_closed in fn;cbn [rename] in fn.
 pose proof(tApp fn tab)as r;unfold subst in r;rewrite replace_rename in r.
 rewrite sub in r. eapply tConv;[exact r|apply formation;intro i;exact(lift_closed_typed G _ _ (sort_bit(bits_entry bits i)))|].
 apply agrees;intro i;unfold field,vals;cbn [replace];rewrite replace_lift_closed.
 change(app(@lift_closed n (table bits))(lift_closed(point(length bits)i)) =ᵝ lift_closed(ty bits i)).
 exact(rename_equiv empty_renaming _ _ (table_read bits i)).
Qed.
Definition yes bits (w:wire) :=
 (forall i,In i(fst w)->bits_entry bits i=true)->bits_entry bits(snd w)=true.
Fixpoint find_false bits (args:list nat) : {i | In i args /\ bits_entry bits i=false}
 + {forall i,In i args -> bits_entry bits i=true}.
Proof.
 destruct args as [|i rest];[right;intros j h;inversion h|].
 destruct(bits_entry bits i)eqn:bit;[destruct(find_false bits rest)as [[j found]|all]|].
 - left;exists j;simpl;tauto.
 - right;intros j [<-|h];auto.
 - left;exists i;simpl;auto.
Defined.
Definition clause_args bits args j : forall n (G:Ctx nat n),
 (forall i,In i args -> built G(vals bits i)) -> yes bits(args,j) -> built G(vals bits j).
Proof.
 intros n G env ok;destruct(bits_entry bits j)eqn:b.
 - exists(lift_closed top_proof);unfold vals,ty;rewrite b;apply lift_closed_typed,top_inhabited.
 - destruct(find_false bits args)as [[i [in_args bad]]|all].
   + destruct(env i in_args)as [x typed];exists x;unfold vals,ty in *;rewrite b;rewrite bad in typed;exact typed.
   + exfalso;pose proof(ok all)as bad;change(bits_entry bits j=true)in bad;congruence.
Defined.
Lemma meaning_ext {n} (F H:nat->Term nat n) a (eq:forall i,F i=H i) : meaning F a=meaning H a.
Proof. induction a;cbn [meaning];congruence. Qed.
Definition curry bits args : forall rest j n (G:Ctx nat n),
 (forall i,In i rest->built G(vals bits i)) -> yes bits(args++rest,j) ->
 built G(meaning(vals bits)(entry args j)).
Proof.
 induction args as [|i args ih];intros rest j n G env valid.
 - exact(clause_args bits rest j n G env valid).
 - pose(T:=vals bits i : Term nat n).
   assert(e:forall x,In x(i::rest)->built(G & T)(vals bits x)).
   { intros x at_x;destruct(Nat.eq_dec i x)as [<-|diff].
     - exists V0;pose proof(tV (G & T) fzero)as p;change(Typed (G & T) V0(shift T))in p;
       unfold T,vals in p;rewrite <-lift_closed_shift in p;exact p.
     - destruct(env x ltac:(destruct at_x;tauto))as [z hz];exists(shift z).
       unfold vals;rewrite lift_closed_shift;exact(weakening RankSorts _ _ T hz). }
   assert(rest_valid:yes bits(args++i::rest,j)).
   { intro all;apply valid;intros x h;cbn [fst] in *;simpl in h;apply all;apply in_app_iff;
     destruct h as [<-|h];[right;left;reflexivity|apply in_app_iff in h as [m|m];[left|right;right];assumption]. }
   destruct(ih _ j _ _ e rest_valid)as [z hz];exists(lam T z).
   apply(tLam (lift_closed_typed G _ _ (sort_bit(bits_entry bits i)))).
   unfold shift;rewrite mapped. rewrite (meaning_ext _ (@vals (S n) bits) _ ltac:(intro x;unfold vals;apply eq_sym,lift_closed_shift)).
   exact hz.
Defined.
Print Assumptions at_table.
Print Assumptions curry.
