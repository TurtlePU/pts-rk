From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMPatternRules.
Import ListNotations.
Fixpoint incompatible a b:=match a,b with
 |Wire _,_|_,Wire _=>false|Nil,Nil|Blank,Blank=>false|NetWords.Bit i a,NetWords.Bit j b=>negb(Bool.eqb i j)||incompatible a b
 |Leaf a,Leaf b|LastFrame a,LastFrame b=>incompatible a b
 |Cell a b,Cell x y|Fork a b,Fork x y|LeftFrame a b,LeftFrame x y=>incompatible a x||incompatible b y
 |RightFrame a b c,RightFrame x y z=>incompatible a x||incompatible b y||incompatible c z|_,_=>true end.
Fixpoint orthogonal(stock:list patch):=match stock with []=>true|p::ps=>forallb(fun q=>incompatible(fst p)(fst q))ps&&orthogonal ps end.
Lemma apart a:forall b,incompatible a b=true->forall e f,plug e a<>plug f b.
Proof.
 induction a;intros t D e f;destruct t;cbn [incompatible] in D;try discriminate;cbn [plug];intro E;try discriminate.
 all:repeat match goal with D:(_||_)=true|-_=>apply orb_true_iff in D;destruct D end.
 all:try solve[match goal with H:incompatible ?x ?y=true,I:forall b,incompatible ?x b=true->_|-_=>eapply(I y H e f);congruence end].
 all:repeat match goal with b:bool|-_=>destruct b end;cbn in *;congruence.
Qed.
Lemma unique_input stock:orthogonal stock=true->forall p q,In p stock->In q stock->forall a b,plug a(fst p)=plug b(fst q)->p=q.
Proof. induction stock as [|r s IH];intros O p q P Q a b H;[contradiction|];apply andb_true_iff in O as [A O];rewrite forallb_forall in A.
 destruct P as [<-|P],Q as [<-|Q];auto;[exfalso;eapply (apart _ _ (A q Q));exact H|exfalso;eapply(apart _ _ (A p P));symmetry;exact H|eapply IH;eauto]. Qed.
Definition slot_value env i:=nth i env Nil.
Fixpoint grab key keys values:=match keys,values with
 |j::js,v::vs=>if key=?j then v else grab key js vs|_,_=>Nil end.
Lemma grab_map keys env i:In i keys->grab i keys(map(slot_value env)keys)=slot_value env i.
Proof. induction keys;cbn;[tauto|intros I;destruct(i=?a)eqn:E;[now apply Nat.eqb_eq in E;subst|];apply IHkeys;destruct I;[subst;rewrite Nat.eqb_refl in E;discriminate|assumption]]. Qed.
Fixpoint fill keys values p:=match p with Wire i=>grab i keys values|Nil=>Nil|Blank=>Blank
 |NetWords.Bit b x=>NetWords.Bit b(fill keys values x)|Leaf x=>Leaf(fill keys values x)|Cell x y=>Cell(fill keys values x)(fill keys values y)
 |Fork x y=>Fork(fill keys values x)(fill keys values y)|LeftFrame x y=>LeftFrame(fill keys values x)(fill keys values y)
 |RightFrame x y z=>RightFrame(fill keys values x)(fill keys values y)(fill keys values z)|LastFrame x=>LastFrame(fill keys values x)end.
Lemma fill_agrees p:forall keys env,incl (wires p)keys->fill keys(map(slot_value env)keys)p=plug env p.
Proof. induction p;intros keys env H;cbn [wires] in H;cbn [fill plug];try solve[reflexivity|apply grab_map,H;now left];
 repeat match goal with H:incl(_++_) _|-_=>apply incl_app_inv in H;destruct H end;f_equal;auto. Qed.
Definition choose (p:patch) x:=let '(before,after):=p in match walk[x][] (probes before) with
 |Some([] , fields)=>Some(fill(wires before)(rev fields)after)|_=>None end.
Lemma choose_exact p x y:linear p->realizes p x y->choose p x=Some y.
Proof. destruct p as [lhs rhs];intros [P N] [env [<- <-]];unfold choose;cbn [fst snd] in *;rewrite collect,app_nil_r,rev_involutive;f_equal;apply fill_agrees.
 intros i I;apply (Permutation_in i (Permutation_sym P)),I. Qed.
