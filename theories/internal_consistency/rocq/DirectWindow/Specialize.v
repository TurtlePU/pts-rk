From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic DirectRFiniteTables.
From DirectWindow Require Import Window Ladder Replay Observer Sequent Rule Proposition Sheet Ports GroundTerms Fold.
Import Core CommonCodes Structural NegativeLogic FiniteTables ListNotations.
Definition bits L names := map(fun q=>eval L zero_env(sentence q))names.
Lemma refers L names i : bits_entry(bits L names)i=eval L zero_env(sentence(label names i)).
Proof. revert i;induction names;intros [|i];cbn [bits_entry bits map label nth];first [reflexivity|apply IHnames]. Qed.
Lemma row_true L names w : reads L zero_env (spec names w) -> yes(bits L names)w.
Proof.
 destruct w as [args j];unfold spec,clause,yes;cbn [fst snd];rewrite refers.
 induction args as [|i args ih];intros row env;[exact row|].
 apply ih;[apply(proj1(implies _ _ _ _) row);unfold reads;rewrite <-refers;apply env;left;reflexivity|].
 intros k inside;apply env;right;exact inside.
Qed.
Lemma bills L names ws : reads L zero_env(ledger names ws) ->
 forall w, In w ws -> yes(bits L names)w.
Proof.
 induction ws as [|w ws ih];intros paid x m;[inversion m|].
 change (reads L zero_env(E.And(spec names w)(ledger names ws))) in paid;
 apply conj in paid as [h t];destruct m as [<-|inside];[apply row_true|apply ih];auto.
Qed.
Definition contract ws := fun a=>fold_left(fun x y=>arr y x)(map instruction ws)a.
Definition fill ws b : forall n (G:Ctx nat n) a f, (forall w,In w ws -> yes b w) ->
 Typed G f(meaning(vals b)(contract ws a)) -> built G(meaning(vals b)a).
Proof.
 induction ws as [|[ports j] ws ih];intros n G a f all typed;[now exists f|].
 destruct(ih _ G (arr(entry ports j)a) f (fun w h=>all w (or_intror h)) typed)as [rest ok].
 assert(paid:yes b(ports++[],j))by(rewrite app_nil_r;apply all;left;reflexivity).
 destruct(curry b ports [] j n G (fun i inside=>ltac:(inversion inside)) paid)as [key given].
 exists(app rest key);exact(arrow_application _ _ _ _ _ ok given).
Defined.
Definition K names ws := signature (length (names:list sequent)) (contract ws(col 0)).
Definition port L names ws (paid:reads L zero_env(ledger names ws)) :
 built ε (Arrow(K names ws)(truth(eval L zero_env(sentence(label names 0))))).
Proof.
 pose(G:=ε & K names ws). pose(b:=bits L names).
 assert(fits:length b=length names)by apply map_length.
 assert(given:Typed G V0(lift_closed(signature(length b)(contract ws(col 0))))).
 { rewrite fits;change(Typed G V0(@lift_closed 1(K names ws)));rewrite lift_closed_shift,lift_closed_zero;apply(tV G fzero). }
 pose proof(at_table G b _ V0 given)as read_table.
 destruct(fill ws b _ G _ _ (bills _ _ _ paid) read_table)as [body ok].
 exists(lam(K names ws)body);apply(tLam(signature_formed _ _));cbn [meaning] in ok.
 unfold vals,ty,b in ok;rewrite refers,lift_closed_shift,lift_closed_zero in ok;exact ok.
Defined.
Definition compiled {q}(p:sheet q) : built ε (K(labels p)(layout p 0)).
Proof. unfold K,contract;rewrite effective;exact(inhabitant p). Defined.
Print Assumptions port.
Print Assumptions compiled.
