//! Module containing version of HashHeap that uses Rc to duplicate keys in
//! the hashmap and the vector of key-value pairs.  Easier to implement.

use std::collections::HashMap;
use std::rc::Rc;
use std::hash::Hash;

fn left(i:usize) -> usize { 2*i+1 }
fn right(i:usize) -> usize { 2*i+2 }
fn parent(i:usize) -> usize { if i==0 { 0 } else {(i-1)/2} }

/// Structure of a HashHeap that uses Rc<K>
pub struct RcHashHeap<K,V> {
   map : HashMap<Rc<K>,usize>,
   heap : Vec<(Rc<K>,V)>,
   maxheap : bool,
}
impl<K:Hash+Eq,V:PartialOrd> RcHashHeap<K,V> {

  /// Creates RcHashHeap with requested capacity.  The boolean argument mh
  /// determines if it will be a max heap (true) or min heap (false).
  pub fn with_capacity(mut cap:usize, mh:bool) -> Self {
    if cap<2 { cap=2; }
    RcHashHeap { map:HashMap::with_capacity(cap), heap:Vec::with_capacity(cap), maxheap:mh }
  }
  /// Conveniently creates a new maxheap with capacity 16.
  pub fn new_maxheap() -> Self { Self::with_capacity(16,true) }
  /// Conveniently creates a new minheap with capacity 16.  
  pub fn new_minheap() -> Self { Self::with_capacity(16,false) }

  /// Number of key-value pairs in the structure.
  pub fn len(&self) -> usize { self.heap.len() }

  fn lt(&self, a:&V, b:&V) -> bool { if self.maxheap {a<b} else {b<a} }

  fn swap(&mut self, i:usize, k:usize) {
     if i==k { return; }
     self.heap.swap(i,k);
     self.map.get_mut(&self.heap[i].0).map(|n|*n=i);
     self.map.get_mut(&self.heap[k].0).map(|n|*n=k);     
  }

  fn swapup(&mut self, mut i:usize) -> usize {
    let mut pi = parent(i);
    while i>0 && self.lt(&self.heap[pi].1,&self.heap[i].1) {
      self.swap(i,pi);
      i = pi;
      pi = parent(i);
    }
    i
  }//swapup

  fn swapdown(&mut self, mut i:usize) -> usize {
    let mut sc = 1;
    while sc>0 {
      sc = 0;
      let (lf,rt) = (left(i), right(i));
      if lf<self.heap.len() && self.lt(&self.heap[i].1,&self.heap[lf].1) {
        sc = lf;
      }
      if rt<self.heap.len() && self.lt(&self.heap[i].1,&self.heap[rt].1)
         && self.lt(&self.heap[lf].1,&self.heap[rt].1) {
         sc = rt;
      }
      if sc > 0 {
        self.swap(i,sc);
        i = sc;
      }
    }//while
    i
  }//swapdown

  /// Returns reference to value associated with key, if it exists.
  /// This is a O(1) operation.
  pub fn get(&self, key:&K) -> Option<&V> {
    if let Some(i) = self.map.get(key) {
      Some(&self.heap[*i].1)
    }
    else { None }
  }

  /// Removes the value associated with the key and return the owned key-value
  /// pair, if it exists.  This is an O(log n) operation.
  pub fn remove(&mut self, key:&K) -> Option<(K,V)> {
    if let Some(i) = self.map.remove(key) {
       let last = self.heap.len()-1;
       self.swap(i,last);
       let temp = self.heap.pop();
       if i!=last {
         let k = self.swapup(i);
         if i==k { self.swapdown(i); }
       }
       temp.and_then(|(rk,v)|Rc::into_inner(rk).map(|k|(k,v)))
    }
    else { None }
  }

  /// Either compute a new value for owned key when there's no previous value,
  /// or modify the existing value if there is one.  Returns false if
  /// a modification was made and true if no previous value existed.
  /// For example, `.and_compute(|opt|opt.map(|x|x+1).unwrap_or(0))` will
  /// either increment the existing value by 1 and return false, or insert
  /// value 0 for the key and return true.  This operation is O(log n) plus
  /// the cost of calling the closure.
  pub fn and_compute<F:FnOnce(Option<V>)->V>(&mut self, key:K, f:F) -> bool
  {
    if let Some(j) = self.map.get(&key) {
       let i = *j;
       let last = self.heap.len()-1;
       let (rk,v) = self.heap.swap_remove(i);
       let val = f(Some(v));
       self.heap.push((rk,val));
       self.heap.swap(i,last);
       let k = self.swapup(i);
       if k==i { self.swapdown(i); }
       false
    }
    else {
      let val = f(None);
      let rk = Rc::new(key);
      self.heap.push((Rc::clone(&rk),val));
      self.map.insert(rk,self.heap.len()-1);
      self.swapup(self.heap.len()-1);
      true
    }
  }

  /// Modifies the value associated with the key.  It automatically adjusts
  /// the position of the new entry in the heap.  Returns true on success and
  /// false if the key was not found.  This operation runs in O(log n) plus the
  /// cost of calling the closure.
  pub fn modify<F:FnOnce(&mut V)>(&mut self, key:&K, f:F) -> bool {
    if let Some(j) = self.map.get(key) {
      let i = *j;
      f(&mut self.heap[i].1);
      let k = self.swapup(i);
      if k==i { self.swapdown(i); }
      true
    }
    else {
      false
    }
  }//and_modify

  /// Either insert a new key-value pair or modify the value associated with
  /// the key.  This operation runs in O(log n) time.
  pub fn insert(&mut self, key:K, mut val:V) -> Option<V> {
    if let Some(j) = self.map.get(&key) {
      let i = *j;
      core::mem::swap(&mut val, &mut self.heap[i].1);
      let k = self.swapup(i);
      if i==k { self.swapdown(i); }
      Some(val)
    }
    else {
      let rk = Rc::new(key);
      self.heap.push((Rc::clone(&rk), val));
      self.map.insert(rk, self.heap.len()-1);
      self.swapup(self.heap.len()-1);
      None
    }
  }

  /// Pushes a new key-value pair into the heap, returning false if the key
  /// already exists.  This operation is average-case O(1).
  pub fn push(&mut self, key:K, val:V) -> bool {
    if self.map.contains_key(&key) { false }
    else {
      let rk = Rc::new(key);
      self.heap.push((Rc::clone(&rk), val));
      self.map.insert(rk, self.heap.len()-1);
      self.swapup(self.heap.len()-1);
      true
    }
  }

  /// Removes the highest priority key-value pair, if it exists.  This operation
  /// costs O(log n).
  pub fn pop(&mut self) -> Option<(K,V)> {
    if self.heap.len()==0 { return None; }
    self.swap(0,self.heap.len()-1);
    let temp = self.heap.pop();
    if self.heap.len()>0 { self.swapdown(0); }
    temp.and_then(|(rk,v)|{
      self.map.remove(&rk);
      Rc::into_inner(rk).map(|k|(k,v))
    })
  }

  /// Returns reference to highest priority key-value pair, if it exists.  This
  /// operation costs O(1).
  pub fn peek(&self) -> Option<(&K,&V)> {
    if self.heap.len()==0 { return None; }
    let r = &self.heap[0];
    Some((&r.0, &r.1))
  }

  /// Attempts to replace the top key-value pair of the structure with a new
  /// pair.  It will change the value if the key already exists, and pop the
  /// top value if it exists.  It will insert the specified key-value in any
  /// case.  This operation costs O(log n) time.
  pub fn push_n_pop(&mut self, key:K, mut val:V) -> Option<(K,V)> {
    if let Some(j) = self.map.get(&key) {
      let i = *j;
      core::mem::swap(&mut val, &mut self.heap[i].1);
      let k = self.swapup(i);
      if i==k { self.swapdown(i); }
      Some((key,val))
    }
    else {
      let rk = Rc::new(key);
      let mut newentry = (Rc::clone(&rk),val);
      if self.heap.len()==0 {
        self.heap.push(newentry);
        self.map.insert(rk,0);
        None
      }
      else {
        core::mem::swap(&mut newentry, &mut self.heap[0]);
        self.map.insert(rk,0);
        self.swapdown(0);
        let (rck,v) = newentry;
        self.map.remove(&rck);
        Rc::into_inner(rck).map(|k|(k,v))
      }
    }
  }//push_n_pop

  /// Determines if a key exists.  This is an O(1) operation
  pub fn contains_key(&self, key:&K) -> bool {
    self.map.contains_key(key)
  }

  /// Determines if a value exists.  This is an O(n) operation.
  pub fn contains_val(&self, val:&V) -> bool {
    for (_,v) in self.heap.iter() {
      if val==v { return true;}
    }
    false
  }

  /// Creates an immutable iterator over all key-value pairs in the
  /// structure in no particular order, except that the first
  /// key-value iterated will be of the highest priority.
  pub fn iter<'t>(&'t self) -> impl Iterator<Item=(&'t K,&'t V)> {
  self.heap.iter().map(|(rk,v)|(&**rk,v)) }

  /// Creates an immutable iterator over all keys.
  pub fn iter_keys<'t>(&'t self) -> impl Iterator<Item=(&'t K)> {
    self.heap.iter().map(|(rk,_)|&**rk)
  }

  /// Creates an immutable iterator over all values.
  pub fn iter_vals<'t>(&'t self) -> impl Iterator<Item=(&'t V)> {
    self.heap.iter().map(|(_,v)|v)
  }  

  /// Creates a destructive iterator over the structure by repeatedly calling
  /// .pop().  This returns a stream of key-values from highest to lowest
  // priority.
  pub fn priority_stream<'t>(&'t mut self) -> RcPriorityStream<'t,K,V> {
    RcPriorityStream { heap : self }
  }

  /// Creates a max- or min-heap (depending on mh) from an iterator over
  /// key-value pairs using the heapify algorithm.  This operation costs O(n).
  pub fn heapify<I:IntoIterator<Item=(K,V)>>(iter : I, mh:bool) -> Self {
    let mut hh = if mh {Self::new_maxheap()} else {Self::new_minheap()};
    let mut i = 0;
    for (k,v) in iter {
      let rk = Rc::new(k);
      hh.heap.push((Rc::clone(&rk),v));
      hh.map.insert(rk,i);
      i+=1;
    }
    let ln = hh.heap.len();
    i = ln - (ln+1)/2;  // number of non-leaf nodes
    while i>0 {
      hh.swapdown(i-1);
      i -= 1;
    }
    hh
  }

}//impl RcHashHeap

pub struct RcPriorityStream<'t,K,V> {
  heap : &'t mut RcHashHeap<K,V>,
}
impl<'t,K:Hash+Eq,V:PartialOrd> Iterator for RcPriorityStream<'t,K,V> {
  type Item = (K,V);
  fn next(&mut self) -> Option<Self::Item> {
    self.heap.pop()
  }
}

impl<K: Hash + Eq, V: PartialOrd> core::ops::Index<&K> for RcHashHeap<K,V> {
    type Output = V;
    fn index(&self, index: &K) -> &Self::Output {
        self.get(index).expect("key not found")
    }
} //impl Index


fn test() {
  let kv = vec![("mary",3.5), ("larz",2.9), ("narx",1.8), ("parv",2.6)];
  let mut hh = RcHashHeap::heapify(kv,true);
  hh.insert("oarw",3.2);
  for (k,v) in hh.priority_stream() { println!("{}:{}",k,v); }  
/*
  let mut hh = RcHashHeap::new_maxheap();
  hh.insert("mary",3.5);
  hh.insert("larz",2.9);
  hh.insert("narx",1.8);
  hh.insert("parv",3.0);
  hh.insert("oarw",2.6);
  hh.modify(&"parv",|n|*n+=0.8);
  println!("push_n_pop {:?}", hh.push_n_pop("gary",3.1));
  //hh.remove(&"oarw");
  //println!("{:?}",hh.pop());
  for (k,v) in hh.iter() { println!("{}:{}",k,v); }
  println!("----------");
  for (k,v) in hh.priority_stream() { println!("{}:{}",k,v); }
*/  
}
