From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetEnv NetVector NetProgram NetSearchTemplate NetSourceProgram PRAMProgram PRAMSourceTape PRAMPatternRules PRAMCodePattern PRAMSourceProgramRules RAMSourceContexts.
Import ListNotations.
Definition regs:=[LowReg;HighReg;MidReg;KeyReg;PivotReg].
Definition sides:=[LeftBank;RightBank].
Definition operators:=[Plus;Minus;Times;Smaller;Same;PRAMProgram.Bit].
Definition bins:=map Operator operators++PublishPair::map Binding regs.
Definition categories:=[Expression;Program].
Definition sites:=[parse_const;parse_lane;parse_half;parse_select;parse_publish;parse_branch;finish_bits;finish_literal;apply_choice]++
 map parse_variable regs++map parse_read sides++map parse_op operators++map parse_assign regs++
 map advance_bit [false;true]++map rewind_bit [false;true]++map apply_unary [DoHalf;DoRead LeftBank;DoRead RightBank]++
 flat_map(fun o=>map(push_next o)categories)bins++map apply_binary bins++map push_first categories++map push_second categories.
Definition stock:=map pattern sites.
Lemma member id:In(pattern id)stock.
Proof. apply in_map;destruct id;repeat match goal with
 |x:two_op|-_=>destruct x|x:category|-_=>destruct x|x:unary_op|-_=>destruct x|x:reg|-_=>destruct x|x:source|-_=>destruct x|x:arithmetic|-_=>destruct x|x:bool|-_=>destruct x end;
 cbn [sites regs sides operators bins categories List.app map flat_map In];repeat first[left;reflexivity|right]. Qed.
Lemma port_wires i:wires(port_node i)=[].
Proof. induction i;cbn;auto. Qed.
Ltac wire_simpl:=repeat first[rewrite wire_packed|rewrite code_wires|rewrite port_wires|progress cbn [wires flat_map List.app]].
Lemma local_linear id:linear(pattern id).
Proof. destruct id;try destruct u;try destruct o;
 unfold linear;cbn [pattern fst snd];unfold parsing,rewind,returned,literal,ctx_unary,ctx_next,ctx_finish,ctx_first,ctx_second,ctx_third,single_code,paired_code,choose_code_node,literal_node,zip,fan_node,atom;
 wire_simpl.
 all:split;[apply NoDup_Permutation|]. all:try solve[repeat constructor;cbn;intuition congruence];cbn;intuition congruence.
Qed.
Lemma installed:Forall linear stock.
Proof. apply Forall_forall;intros p I;apply in_map_iff in I as [id [<- _]];apply local_linear. Qed.
Definition trace x n y:=path stock (picture x)n(picture y).
Lemma stay_here x:trace x 0 x. Proof. apply stay. Qed.
Lemma advance s n t:located s(step s)->trace(step s)n t->trace s(S n)t.
Proof. intros [i E] Next;eapply fire;[apply member|exact E|exact Next]. Qed.
Lemma through x n y:trace x n y->forall m z,trace y m z->trace x(n+m)z.
Proof. intros P m z Q;exact(joined _ _ _ _ P _ _ Q). Qed.
Lemma reading_bit x xs k:located(Literal(stream x)xs k)(step(Literal(stream x)xs k)).
Proof. destruct x;[localize finish_bits [stream xs;stack k]|localize(advance_bit b)[stream x;stream xs;stack k]]. Qed.
Lemma rewinding x xs k:located(Rewind x xs k)(step(Rewind x xs k)).
Proof. destruct x;[localize finish_literal [stream xs;stack k]|localize(rewind_bit b)[stream x;stream xs;stack k]]. Qed.
Ltac firing:=eapply advance;[first[apply expression_case|apply program_case|apply pushed;discriminate|apply reading_bit|apply rewinding]|].
Lemma restore back:forall out k,trace(Rewind back out k)(S(length back))(Done(literal_site(Op(BroadcastWord(rev back++out))))k).
Proof. induction back;intros;[firing;apply stay_here|firing;replace(rev(a::back)++out)with(rev back++a::out)by(cbn [rev];now rewrite <-app_assoc);apply IHback]. Qed.
Lemma reading xs:forall out k,trace(Literal(stream xs)out k)(S(length xs))(Rewind(rev xs++out)[]k).
Proof. induction xs;intros;[firing;apply stay_here|firing;replace(rev(a::xs)++out)with(rev xs++a::out)by(cbn [rev];now rewrite <-app_assoc);apply IHxs]. Qed.
Lemma literal_steps xs k:trace(Literal(stream xs)[]k)(2*length xs+2)(Done(literal_site(Op(BroadcastWord xs)))k).
Proof. pose proof(reading xs [] k)as X;rewrite app_nil_r in X;pose proof(restore(rev xs)[]k)as Y;rewrite rev_involutive,app_nil_r,rev_length in Y;
 replace(2*length xs+2)with(S(length xs)+S(length xs))by lia;eapply through;eassumption. Qed.
Theorem expression_exact e:forall k,trace(Parse Expression(expr_node e)k)(efee e)(Done(NetVector.compile 0 e)k).
Proof. induction e as [n| |r|e IH|s e IH|op a A b B|c C a A b B];intros k;cbn [efee NetVector.compile].
 - firing;replace(S(S(2*length(numeral n))))with(2*length(numeral n)+2)by lia;apply literal_steps.
 - firing;apply stay_here.
 - destruct r;firing;apply stay_here.
 - firing;replace(S(efee e))with(efee e+1)by lia;eapply through;[apply IH|firing;apply stay_here].
 - destruct s. all:firing;replace(S(efee e))with(efee e+1)by lia;eapply through;[apply IH|firing;apply stay_here].
 - destruct op. all:replace(3+efee a+efee b)with(S(efee a+S(efee b+1)))by lia;firing;eapply through;[apply A|firing;eapply through;[apply B|firing;apply stay_here]].
 - replace(4+efee c+efee a+efee b)with(S(efee c+S(efee a+S(efee b+1))))by lia;firing;eapply through;[apply C|firing;eapply through;[apply A|firing;eapply through;[apply B|firing;apply stay_here]]]. Qed.
Theorem program_exact p:forall k,trace(Parse Program(program_node p)k)(pfee p)(Done(compile_program 0 p)k).
Proof. induction p as [a b|r e p IH|e a A b B];intros k;cbn [pfee compile_program].
 - replace(3+efee a+efee b)with(S(efee a+S(efee b+1)))by lia;firing;eapply through;[apply expression_exact|firing;eapply through;[apply expression_exact|firing;apply stay_here]].
 - destruct r. all:replace(3+efee e+pfee p)with(S(efee e+S(pfee p+1)))by lia;firing;eapply through;[apply expression_exact|firing;eapply through;[apply IH|firing;apply stay_here]].
 - replace(4+efee e+pfee a+pfee b)with(S(efee e+S(pfee a+S(pfee b+1))))by lia;firing;eapply through;[apply expression_exact|firing;eapply through;[apply A|firing;eapply through;[apply B|firing;apply stay_here]]]. Qed.
