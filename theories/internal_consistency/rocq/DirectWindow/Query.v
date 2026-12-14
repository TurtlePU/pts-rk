(** Query-specific export. Fields 12 and 13 are the original ProofQuery and
    BottomQuery opcodes. Both fields receive the actual checker results on
    the same two inputs. Field 5 denotes falsity. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic DirectRFiniteTables.
From PTSrk.SelfConsistency Require ArithmeticCheckerProgram.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Matrix Ladder Observer Sequent Ports Sheet
 Proposition Specialize Use GroundTerms Fold Order Frontier Small Fixed.
Import DirectRKernel.Core DirectRCommonCodes.CommonCodes DirectRStructural.Structural NegativeLogic FiniteTables ListNotations.
Module Op := ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Inductive query := proof_query | bottom_query.
Definition opcode q := match q with proof_query=>Op.ProofQuery|bottom_query=>Op.BottomQuery end.
Definition address q := Op.opcode_number(opcode q).
Definition matrix q := match q with proof_query=>Observation.Published.ProofTrace|bottom_query=>Observation.Published.A end.
Definition wires q ordered : list wire := ([0;address q],5)::Frontier.methods ordered.
Definition goal q := arr(col(address q))(col 5).
Definition K q ordered := signature 14 (contract (wires q ordered)(goal q)).
Definition hypotheses q := map instruction(wires q true).
Definition replay q : proof [] (contract(wires q true)(goal q)).
Proof.
 apply(discharge (hypotheses q)(goal q)).
 apply (elim _ (col 0));[exact(index (hypotheses q) 0 ltac:(vm_compute;lia))|].
 apply (elim _ (col 1));[exact(index (hypotheses q) 1 ltac:(vm_compute;lia))|].
 apply (elim _ (col 4));[|exact(index (hypotheses q) 5 ltac:(vm_compute;lia))].
 apply (elim _ (col 3));[|exact(index (hypotheses q) 4 ltac:(vm_compute;lia))].
 apply (elim _ (col 2));[exact(index (hypotheses q) 2 ltac:(vm_compute;lia))|exact(index (hypotheses q) 3 ltac:(vm_compute;lia))].
Defined.
Definition t q := proj1_sig(observation 14 _ (replay q)).
Theorem typed q : Typed ε (t q)(K q true).
Proof. apply(proj2_sig(observation 14 _ (replay q))). Qed.
Theorem formed q ordered : Typed ε (K q ordered)(𝓤 3).
Proof. destruct q,ordered;apply(signature_formed 14). Qed.
Definition table bs ws proof_bit bottom_bit := view bs ws ++ repeat false 7 ++ [proof_bit;bottom_bit].
Lemma number bs ws a b : length(table bs ws a b)=14.
Proof. reflexivity. Qed.
Lemma result_at q bs ws p w : bits_entry(table bs ws (Observation.accepts (matrix proof_query)p w)
 (Observation.accepts (matrix bottom_query)p w))(address q)=Observation.accepts(matrix q)p w.
Proof. destruct q;reflexivity. Qed.
Definition bit q (a b:bool) := match q with proof_query=>a|bottom_query=>b end.
Lemma focus q bs ws a b : bits_entry(table bs ws a b)(address q)=bit q a b.
Proof. destruct q;reflexivity. Qed.
Lemma prefix bs ws a b i : i<5 ->
 bits_entry(table bs ws a b)i=bits_entry(view bs ws)i.
Proof. destruct i as [|[|[|[|[|i]]]]];intros;try reflexivity;lia. Qed.
Lemma first_five flag w : In w(Frontier.methods flag) ->
 snd w<5 /\ forall i,In i(fst w)->i<5.
Proof.
 destruct flag;simpl;intros member;repeat destruct member as [<-|member];try contradiction;
 simpl;split;intros;intuition (subst;lia).
Qed.
Lemma methods_paid q bs ws a b (live:0<length bs) (rules:forall w,In w ws -> yes bs w)
 (exclusion:bit q a b=true -> bits_entry bs 0=false) :
 forall w, In w (wires q (scan(length bs)ws)) -> yes(table bs ws a b)w.
Proof.
 intros w [<-|old].
 - intro available. pose proof(available 0 (or_introl eq_refl))as root.
   pose proof(available (address q) (or_intror(or_introl eq_refl)))as accepts.
   change(bits_entry(table bs ws a b)(address q)=true)in accepts;rewrite focus in accepts.
   change(bits_entry bs 0=true)in root;rewrite (exclusion accepts) in root;discriminate.
 - pose proof(Frontier.admission _ _ live rules w old)as ok.
   destruct(first_five _ _ old)as [out args];intro avail.
   rewrite prefix by exact out;apply ok;intros i at_i;rewrite <- (prefix bs ws a b i (args i at_i));apply avail,at_i.
Qed.
Definition specialize_bits q bs ws a b (live:0<length bs) (rules:forall w,In w ws->yes bs w)
 (exclusion:bit q a b=true->bits_entry bs 0=false) :
 built ε (Arrow(K q(scan(length bs)ws))(Arrow(truth(bit q a b))Bottom)).
Proof.
 pose(work:=table bs ws a b);pose(ordered:=scan(length bs)ws);pose(C:=K q ordered);pose(G:=ε & C).
 assert(given:Typed G V0(lift_closed(signature(length work)(contract(wires q ordered)(goal q))))).
 { change(Typed G V0(@lift_closed 1 C));rewrite lift_closed_shift,lift_closed_zero;apply(tV G fzero). }
 pose proof(at_table G work _ V0 given)as tab.
 destruct(fill (wires q ordered) work _ G (goal q) _ (methods_paid _ _ _ _ _ live rules exclusion) tab)as [z hz].
 exists(lam C z);apply(tLam(formed q ordered)).
 change(Typed G z (Arrow (@lift_closed 1 (truth(bits_entry work(address q)))) (@lift_closed 1 Bottom)))in hz.
 unfold work in hz;rewrite focus in hz;rewrite !lift_closed_shift,!lift_closed_zero in hz;unfold shift;rewrite rename_arrow;exact hz.
Defined.
Section Pair.
Variable em:forall P:Prop,P \/ ~P.
Variables (q:query)(names:list sequent)(ws:list wire)(laws:writable names ws)
 (root:sentence(label names 0)=negative(matrix q))(live:0<length names).
Definition code := K q(scan(length names)ws).
Definition at_pair p w : built ε(Arrow code(Arrow(truth(Observation.accepts(matrix q)p w))Bottom)).
Proof.
 pose(L:=Use.window em names ws laws (matrix q)p w);pose(bs:=Specialize.bits L names).
 pose proof(Use.agreement em names ws laws (matrix q)p w)as yes;fold L in yes.
 pose proof(bills _ _ _ (acquired _ _ _ _ _ yes))as paid.
 assert(len:length bs=length names)by apply map_length.
 pose(a:=Observation.accepts(matrix proof_query)p w);pose(b:=Observation.accepts(matrix bottom_query)p w).
 assert(same:bit q a b=Observation.accepts(matrix q)p w)by(destruct q;reflexivity).
 assert(excl:bit q a b=true->bits_entry bs 0=false).
 { rewrite same;intro hit;unfold bs;rewrite refers,root;exact(rejects _ _ _ _ _ yes hit). }
 destruct(specialize_bits q bs ws a b ltac:(lia) paid excl)as [z hz].
 exists z;rewrite same,len in hz;exact hz.
Defined.
Definition attack p w (accepts:Observation.accepts(matrix q)p w=true) : built ε(Arrow code Bottom).
Proof.
 destruct(at_pair p w)as [run ok];rewrite accepts in ok.
 pose(G:=ε & code).
 pose proof(weakening Ranks.RankSorts _ _ code ok)as in_G.
 unfold shift in in_G;rewrite !rename_arrow in in_G.
 pose proof(tV G fzero)as input.
 pose proof(arrow_application _ _ _ _ _ in_G input)as use_trace.
 pose proof(weakening Ranks.RankSorts _ _ code top_inhabited)as trace.
 exists(lam code(app(app(shift run)V0)(shift top_proof))).
 apply(tLam(formed _ _));eapply arrow_application;eassumption.
Defined.
End Pair.
Print Assumptions formed.
Print Assumptions typed.
Print Assumptions at_pair.
Print Assumptions attack.
